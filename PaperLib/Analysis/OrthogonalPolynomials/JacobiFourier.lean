module

public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Symmetric Jacobi Supremum, Christoffel Endpoint, and Fourier–Bessel Integrals

Establishes classical real- and Fourier-analytic estimates for symmetric Jacobi polynomials
`Polynomial.jacobiPoly ℝ α α n` (`[-1, 1]`) and shifted symmetric Jacobi polynomials
`Polynomial.shiftedJacobiPoly ℝ (α + 1) (α + 1) n` (`[0, 1]`):

1. **Uniform supremum bound (`-1 / 2 ≤ α`)**: for `x ∈ [-1, 1]`,
   `|P_n^{(α, α)}(x)| ≤ P_n^{(α, α)}(1)`, proved via Chebyshev polynomials of the first kind at
   `α = -1 / 2` and Gegenbauer polynomials for `α > -1 / 2`.
2. **Closed-form Christoffel endpoint identity and sharp bound (`-1 / 2 ≤ α`)**:
   `B(α + 1, α + 1) * ∑_{k ≤ N} (P̃_k^{(α, α)}(x))² ≤ B_α (N + 1)^{2α + 2}` on `[0, 1]` with
   `B_α = 1` for `α ≥ 0` and `B_α = 2` for `-1 / 2 ≤ α < 0`, together with the individual degree
   growth bound `O((k + 1)^{2α + 1})`.
3. **Gegenbauer–Bessel Fourier integral (`-1 < α`, `x > 0`)**:
   `∫_{-1}^1 e^{i x t} (1 - t²)^α P_m^{(α, α)}(t) dt` in closed form via `Real.besselJ`,
   obtained by `m`-fold integration by parts of Rodrigues' formula against Poisson's Bessel
   integral.
4. **Shifted Fourier–Jacobi coefficient decay**: exact evaluation and Stirling–Bessel upper bound
   for `∫_0^1 e^{2π i k y} y^α (1 - y)^α p_m^{(α, α)}(y) dy` (`k ∈ ℤ`).

## Main declarations

* `Polynomial.abs_jacobiPoly_self_eval_le_eval_one`: endpoint supremum on `[-1, 1]`.
* `Polynomial.abs_shiftedJacobiPoly_self_eval_le`: shifted endpoint supremum on `[0, 1]`.
* `Polynomial.beta_mul_sum_shiftedJacobi_sq_le`: sharp Christoffel sum bound on `[0, 1]`.
* `Polynomial.beta_mul_shiftedJacobi_sq_le`: individual degree-growth bound on `[0, 1]`.
* `Polynomial.integral_cexp_mul_jacobiWeight_mul_jacobiPoly`: Gegenbauer–Bessel Fourier integral.
* `Polynomial.norm_integral_cexp_mul_shiftedJacobi_eq`: exact shifted Fourier–Jacobi modulus.
* `Polynomial.norm_integral_cexp_mul_shiftedJacobi_le`: Stirling exponential-decay bound.

## References

* Asma BenSaber, Sophie Dabo-Niang, Abderrazek Karoui, *Multivariate nonparametric regression by
  least squares Jacobi polynomials approximations*, arXiv:2202.01283 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Topology

namespace Polynomial

/-! ### 1. Symmetric Jacobi Supremum Bound on `[-1, 1]` and `[0, 1]` -/

section SymmetricSupremum

private lemma ring_choose_add_sub_one_eq_gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Ring.choose ((n : ℝ) + s - 1) n =
      Real.Gamma ((n : ℝ) + s) / ((n.factorial : ℝ) * Real.Gamma s) := by
  have h1 : (n.factorial : ℝ) * Ring.choose ((n : ℝ) + s - 1) n =
      (ascPochhammer ℝ n).eval s := by
    have h : (n.factorial : ℝ) * Ring.multichoose s n = (ascPochhammer ℕ n).smeval s := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s
    (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := n)
  rw [add_comm s (n : ℝ), ← h1] at h2
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn, (Real.Gamma_pos_of_pos hs).ne'] at h2 ⊢
  linarith

private lemma ring_choose_add_sub_one_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 < Ring.choose ((n : ℝ) + s - 1) n := by
  rw [ring_choose_add_sub_one_eq_gamma hs]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (mul_pos (Nat.cast_pos.mpr n.factorial_pos) (Real.Gamma_pos_of_pos hs))

/-- For `α ≥ -1 / 2` and `t ∈ [-1, 1]`, the symmetric Jacobi polynomial `P_n^{(α, α)}` attains
its maximum modulus at the endpoint `t = 1`: `|P_n^{(α, α)}(t)| ≤ P_n^{(α, α)}(1)`. -/
theorem abs_jacobiPoly_self_eval_le_eval_one {α : ℝ} (hα : -1 / 2 ≤ α) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(jacobiPoly ℝ α α n).eval t| ≤ (jacobiPoly ℝ α α n).eval 1 := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · have hT := Chebyshev.T_eq_C_mul_jacobiPoly ℝ n
    have hTt := congrArg (eval t) hT
    have hT1 := congrArg (eval (1 : ℝ)) hT
    simp only [eval_mul, eval_C] at hTt hT1
    have hTcos : |(Chebyshev.T ℝ n).eval t| ≤ 1 := by
      rw [← Real.cos_arccos ht.1 ht.2, Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    have h1cos : (Chebyshev.T ℝ n).eval 1 = 1 := by simp
    have hval1 : Ring.choose (-(1 / 2 : ℝ) + n) n =
        (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) n).eval 1 := by
      rw [h1cos, mul_one] at hT1
      exact hT1
    have hc_pos : 0 < Ring.choose (-(1 / 2 : ℝ) + n) n := by
      rw [show -(1 / 2 : ℝ) + n = (n : ℝ) + (1 / 2 : ℝ) - 1 by ring]
      exact ring_choose_add_sub_one_pos (by norm_num) n
    have hmul : |Ring.choose (-(1 / 2 : ℝ) + n) n * (Chebyshev.T ℝ n).eval t| ≤
        Ring.choose (-(1 / 2 : ℝ) + n) n * 1 := by
      rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left hTcos hc_pos.le
    rw [hTt, mul_one, hval1] at hmul
    simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num] using hmul
  · have hlam : 0 < α + 1 / 2 := by linarith
    have hG := gegenbauerPoly_eq_C_mul_jacobiPoly hlam n
    have hGe := congrArg (eval t) hG
    have hG1 := congrArg (eval (1 : ℝ)) hG
    simp only [eval_mul, eval_C, show α + 1 / 2 - 1 / 2 = α by ring] at hGe hG1
    have hc_num : 0 < Ring.choose ((n : ℝ) + 2 * (α + 1 / 2) - 1) n := by
      rw [show (n : ℝ) + 2 * (α + 1 / 2) - 1 = (n : ℝ) + (2 * α + 1) - 1 by ring]
      exact ring_choose_add_sub_one_pos (by linarith) n
    have hc_den : 0 < Ring.choose ((n : ℝ) + (α + 1 / 2) - 1 / 2) n := by
      rw [show (n : ℝ) + (α + 1 / 2) - 1 / 2 = (n : ℝ) + (α + 1) - 1 by ring]
      exact ring_choose_add_sub_one_pos (by linarith) n
    have hc_pos : 0 < Ring.choose ((n : ℝ) + 2 * (α + 1 / 2) - 1) n /
        Ring.choose ((n : ℝ) + (α + 1 / 2) - 1 / 2) n := div_pos hc_num hc_den
    have habs := abs_gegenbauerPoly_eval_le_eval_one hlam n ht
    rw [hGe, hG1, abs_mul, abs_of_pos hc_pos] at habs
    exact le_of_mul_le_mul_left habs hc_pos

/-- For `α ≥ -1 / 2` and `x ∈ [0, 1]`, the shifted symmetric Jacobi polynomial satisfies
`|shiftedJacobiPoly ℝ (α + 1) (α + 1) n (x)| ≤ (jacobiPoly ℝ α α n).eval 1`. -/
theorem abs_shiftedJacobiPoly_self_eval_le {α : ℝ} (hα : -1 / 2 ≤ α) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(shiftedJacobiPoly ℝ (α + 1) (α + 1) n).eval x| ≤ (jacobiPoly ℝ α α n).eval 1 := by
  rw [shiftedJacobiPoly_def, show α + 1 - 1 = α by ring, eval_comp, eval_sub, eval_mul,
    eval_C, eval_X, eval_one]
  exact abs_jacobiPoly_self_eval_le_eval_one hα n ⟨by linarith [hx.1], by linarith [hx.2]⟩

end SymmetricSupremum

/-! ### 2. Endpoint Christoffel Identity and Sharp Growth Bounds -/

section ChristoffelBounds

private lemma beta_mul_eval_one_sq_div_shiftedNormSq_neg_half (n : ℕ) :
    ProbabilityTheory.beta (-1 / 2 + 1) (-1 / 2 + 1) *
        ((jacobiPoly ℝ (-1 / 2) (-1 / 2) n).eval 1) ^ 2 /
        shiftedJacobiNormSq (-1 / 2 + 1) (-1 / 2 + 1) n =
      if n = 0 then 1 else 2 := by
  have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hhalf, eval_one_jacobiPoly, shiftedJacobiNormSq_def, ProbabilityTheory.beta]
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one]
  cases n with
  | zero =>
    have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [Nat.cast_zero, add_zero, Ring.choose_zero_right, one_pow, mul_one, mul_zero,
      zero_add, Real.Gamma_one, div_one, ↓reduceIte]
    field_simp [hGhalf]
  | succ m =>
    have hch1 : Ring.choose (-1 / 2 + ((m + 1 : ℕ) : ℝ)) (m + 1) =
        Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) /
          (((m + 1).factorial : ℝ) * Real.Gamma (1 / 2)) := by
      rw [show -1 / 2 + ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) - 1 by ring]
      exact ring_choose_add_sub_one_eq_gamma (by norm_num) (m + 1)
    have hch2 : Ring.choose (1 + 2 * ((m + 1 : ℕ) : ℝ) - 2) (m + 1) =
        Real.Gamma (2 * (m : ℝ) + 2) / (((m + 1).factorial : ℝ) * Real.Gamma ((m : ℝ) + 1)) := by
      have hsub : 1 + 2 * ((m + 1 : ℕ) : ℝ) - 2 =
          ((m + 1 : ℕ) : ℝ) + ((m : ℝ) + 1) - 1 := by push_cast; ring
      rw [hsub, ring_choose_add_sub_one_eq_gamma (by positivity) (m + 1)]
      congr 2; push_cast; ring
    have hG2m : Real.Gamma (1 + 2 * ((m + 1 : ℕ) : ℝ)) =
        (2 * (m : ℝ) + 2) * Real.Gamma (2 * (m : ℝ) + 2) := by
      rw [show 1 + 2 * ((m + 1 : ℕ) : ℝ) = (2 * (m : ℝ) + 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hGm : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial m
    have hm_ne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGmhalf : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG2 : Real.Gamma (2 * (m : ℝ) + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    rw [hch1, hch2, hG2m, hGm]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]
    rw [show ((m : ℝ) + 1) + 1 / 2 = (((m + 1 : ℕ) : ℝ) + 1 / 2) by push_cast; ring]
    rw [show ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) by exact_mod_cast hfac]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_ne, hmf_ne, hm1_ne, hGhalf, hGmhalf, hG2]

private lemma beta_mul_eval_one_sq_div_shiftedNormSq_gt {α : ℝ} (hα : -1 / 2 < α) (n : ℕ) :
    ProbabilityTheory.beta (α + 1) (α + 1) *
        ((jacobiPoly ℝ α α n).eval 1) ^ 2 / shiftedJacobiNormSq (α + 1) (α + 1) n =
      (2 * (n : ℝ) + 2 * α + 1) * Real.Gamma ((n : ℝ) + 2 * α + 1) /
        ((n.factorial : ℝ) * Real.Gamma (2 * α + 2)) := by
  rw [eval_one_jacobiPoly, shiftedJacobiNormSq_def, ProbabilityTheory.beta]
  have hch1 : Ring.choose (α + n) n =
      Real.Gamma ((n : ℝ) + (α + 1)) / ((n.factorial : ℝ) * Real.Gamma (α + 1)) := by
    rw [show α + (n : ℝ) = (n : ℝ) + (α + 1) - 1 by ring]
    exact ring_choose_add_sub_one_eq_gamma (by linarith) n
  have hch2 : Ring.choose ((α + 1) + (α + 1) + 2 * n - 2) n =
      Real.Gamma (2 * (n : ℝ) + 2 * α + 1) /
        ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + 2 * α + 1)) := by
    have hsub : (α + 1) + (α + 1) + 2 * (n : ℝ) - 2 =
        (n : ℝ) + ((n : ℝ) + 2 * α + 1) - 1 := by ring
    rw [hsub, ring_choose_add_sub_one_eq_gamma (by linarith [Nat.cast_nonneg (α := ℝ) n]) n]
    congr 2; ring
  have hGtop : Real.Gamma ((α + 1) + (α + 1) + 2 * n) =
      (2 * (n : ℝ) + 2 * α + 1) * Real.Gamma (2 * (n : ℝ) + 2 * α + 1) := by
    rw [show (α + 1) + (α + 1) + 2 * (n : ℝ) = (2 * (n : ℝ) + 2 * α + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have hGa : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGna : Real.Gamma ((n : ℝ) + (α + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hG2a2 : Real.Gamma (2 * α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2na1 : Real.Gamma ((n : ℝ) + 2 * α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hG2n2a1 : Real.Gamma (2 * (n : ℝ) + 2 * α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) + (α + 1) = (n : ℝ) + α + 1 by ring] at hch1 hGna
  rw [hch1, hch2, hGtop, show (α + 1) + (α + 1) = 2 * α + 2 by ring,
    show (n : ℝ) + (α + 1) = (n : ℝ) + α + 1 by ring]
  set G1 : ℝ := Real.Gamma (α + 1)
  set G2 : ℝ := Real.Gamma ((n : ℝ) + α + 1)
  set G3 : ℝ := Real.Gamma (2 * α + 2)
  set G4 : ℝ := Real.Gamma ((n : ℝ) + 2 * α + 1)
  set G5 : ℝ := Real.Gamma (2 * (n : ℝ) + 2 * α + 1)
  field_simp [hGa, hGna, hG2a2, hG2na1, hG2n2a1, hn_ne]

private lemma sum_christoffel_term_eq {α : ℝ} (hα : -1 / 2 < α) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        (2 * (k : ℝ) + 2 * α + 1) * Real.Gamma ((k : ℝ) + 2 * α + 1) /
          ((k.factorial : ℝ) * Real.Gamma (2 * α + 2)) =
      ((N : ℝ) + α + 1) / (α + 1) *
        (Real.Gamma ((N : ℝ) + 2 * α + 2) / ((N.factorial : ℝ) * Real.Gamma (2 * α + 2))) := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have hG2a2 : Real.Gamma (2 * α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  induction N with
  | zero =>
    have hG2a2_eq : Real.Gamma (2 * α + 2) = (2 * α + 1) * Real.Gamma (2 * α + 1) := by
      rw [show 2 * α + 2 = (2 * α + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, mul_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul]
    rw [hG2a2_eq]; field_simp [hα1, hG2a2]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hG_step1 : Real.Gamma (((N + 1 : ℕ) : ℝ) + 2 * α + 2) =
        ((N : ℝ) + 2 * α + 2) * Real.Gamma ((N : ℝ) + 2 * α + 2) := by
      rw [hN1, show (N : ℝ) + 1 + 2 * α + 2 = ((N : ℝ) + 2 * α + 2) + 1 by ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) N])]
    have hG_step2 : Real.Gamma (((N + 1 : ℕ) : ℝ) + 2 * α + 1) =
        Real.Gamma ((N : ℝ) + 2 * α + 2) := by
      congr 1; rw [hN1]; ring
    have hfac : (((N + 1).factorial : ℕ) : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hNne : (N.factorial : ℝ) ≠ 0 := by positivity
    have hNp1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [hG_step1, hG_step2, hfac, hN1]
    field_simp [hα1, hG2a2, hNne, hNp1]
    ring

private lemma one_le_Gamma_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.Gamma x := by
  rcases eq_or_lt_of_le hx with rfl | hx2
  · simp
  · set a : ℝ := (x - 2) / (x - 1)
    set b : ℝ := 1 / (x - 1)
    have hx1 : 0 < x - 1 := by linarith
    have ha : 0 ≤ a := div_nonneg (by linarith) hx1.le
    have hb : 0 ≤ b := div_nonneg zero_le_one hx1.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hx1.ne']; ring
    have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < x)) ha hb hab
    have hlin : a • (1 : ℝ) + b • x = 2 := by
      rw [smul_eq_mul, smul_eq_mul]
      dsimp [a, b]
      field_simp [hx1.ne']
      ring
    rw [hlin] at hconv
    simp only [Function.comp_apply, Real.Gamma_two, Real.log_one, Real.Gamma_one, smul_eq_mul,
      mul_zero, zero_add] at hconv
    have hb_pos : 0 < b := div_pos zero_lt_one hx1
    have hlog : 0 ≤ Real.log (Real.Gamma x) := by
      by_contra! hlt
      have : b * Real.log (Real.Gamma x) < 0 := mul_neg_of_pos_of_neg hb_pos hlt
      linarith
    exact (Real.log_nonneg_iff (Real.Gamma_pos_of_pos (by linarith))).mp hlog

private lemma Gamma_add_nat_add_le (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.Gamma ((N : ℝ) + 1 + p) ≤ (N.factorial : ℝ) * ((N : ℝ) + 1) ^ p := by
  have h1 : (N : ℝ) + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by positivity)
  have h2 : (N : ℝ) + 2 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by positivity)
  have hconv := Real.convexOn_log_Gamma.2 h1 h2 (sub_nonneg.mpr hp1) hp0 (by ring)
  have hlin : (1 - p) • ((N : ℝ) + 1) + p • ((N : ℝ) + 2) = (N : ℝ) + 1 + p := by
    rw [smul_eq_mul, smul_eq_mul]; ring
  rw [hlin] at hconv
  have hG1 : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
  have hG2 : Real.Gamma ((N : ℝ) + 2) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [show (N : ℝ) + 2 = ((N : ℝ) + 1) + 1 by ring, Real.Gamma_add_one (by positivity), hG1]
  have hNfac : 0 < (N.factorial : ℝ) := by positivity
  have hNp1 : 0 < (N : ℝ) + 1 := by positivity
  have hGpos : 0 < Real.Gamma ((N : ℝ) + 1 + p) := Real.Gamma_pos_of_pos (by positivity)
  have hlog : Real.log (Real.Gamma ((N : ℝ) + 1 + p)) ≤
      Real.log ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ p) := by
    simp only [Function.comp_apply, smul_eq_mul, hG1, hG2] at hconv
    rw [Real.log_mul hNfac.ne' (Real.rpow_pos_of_pos hNp1 p).ne', Real.log_rpow hNp1]
    rw [Real.log_mul hNp1.ne' hNfac.ne'] at hconv
    linarith
  exact (Real.log_le_log_iff hGpos (mul_pos hNfac (Real.rpow_pos_of_pos hNp1 p))).mp hlog

private lemma one_add_mul_le_rpow_of_one_le {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    1 + r * x ≤ (1 + x) ^ r := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ r - (1 + r * t)
  have hg : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (r * ((1 + t) ^ (r - 1) - 1)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) (r * (1 + t) ^ (r - 1) * 1) t :=
      (((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl h1t.ne')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 1 + r * u) (r * 1) t := by
      simpa using ((hasDerivAt_id' t).const_mul r).const_add 1
    convert hd1.sub hd2 using 1; ring
  have hg_cont : Continuous g :=
    ((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr (by linarith))).sub
      (continuous_const.add (continuous_const.mul continuous_id))
  have hmono : g 0 ≤ g x :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hg_cont.continuousOn
      (fun t ht ↦ (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Set.Icc 0 x := interior_subset ht
        have h1t : 1 ≤ 1 + t := by linarith [ht'.1]
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.one_le_rpow h1t (by linarith))))
      (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa [g] using hmono

private lemma christoffel_endpoint_sum_le {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ) :
    ProbabilityTheory.beta (α + 1) (α + 1) *
        ∑ k ∈ Finset.range (N + 1),
          ((jacobiPoly ℝ α α k).eval 1) ^ 2 / shiftedJacobiNormSq (α + 1) (α + 1) k ≤
      (if 0 ≤ α then (1 : ℝ) else 2) * ((N : ℝ) + 1) ^ (2 * α + 2) := by
  have hsum_eq :
      ProbabilityTheory.beta (α + 1) (α + 1) *
          ∑ k ∈ Finset.range (N + 1),
            ((jacobiPoly ℝ α α k).eval 1) ^ 2 / shiftedJacobiNormSq (α + 1) (α + 1) k =
        ∑ k ∈ Finset.range (N + 1),
          ProbabilityTheory.beta (α + 1) (α + 1) *
            ((jacobiPoly ℝ α α k).eval 1) ^ 2 / shiftedJacobiNormSq (α + 1) (α + 1) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]
  rcases eq_or_lt_of_le hα with rfl | hgt
  · simp_rw [beta_mul_eval_one_sq_div_shiftedNormSq_neg_half]
    have hif_neg : ¬ (0 ≤ (-1 / 2 : ℝ)) := by norm_num
    simp only [hif_neg, ↓reduceIte]
    have hsum_le : ∑ k ∈ Finset.range (N + 1), (if k = 0 then (1 : ℝ) else 2) ≤
        2 * ((N : ℝ) + 1) := by
      calc ∑ k ∈ Finset.range (N + 1), (if k = 0 then (1 : ℝ) else 2)
          ≤ ∑ _k ∈ Finset.range (N + 1), (2 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
        _ = 2 * ((N : ℝ) + 1) := by simp; ring
    simpa [show 2 * (-1 / 2 : ℝ) + 2 = 1 by norm_num] using hsum_le
  · simp_rw [beta_mul_eval_one_sq_div_shiftedNormSq_gt hgt]
    rw [sum_christoffel_term_eq hgt N]
    by_cases hα0 : 0 ≤ α
    · simp only [hα0, ↓reduceIte, one_mul]
      clear hsum_eq
      induction N with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
          Real.one_rpow]
        have h1 : α + 1 ≠ 0 := by linarith
        have hG : Real.Gamma (2 * α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        rw [div_self h1, div_self hG, one_mul]
      | succ N ih =>
        have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        have hNp1 : 0 < (N : ℝ) + 1 := by positivity
        have hNp2 : 0 < (N : ℝ) + 2 := by positivity
        have hG_step : Real.Gamma (((N + 1 : ℕ) : ℝ) + 2 * α + 2) =
            ((N : ℝ) + 2 * α + 2) * Real.Gamma ((N : ℝ) + 2 * α + 2) := by
          rw [hN1, show (N : ℝ) + 1 + 2 * α + 2 = ((N : ℝ) + 2 * α + 2) + 1 by ring,
            Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) N])]
        have hfac : (((N + 1).factorial : ℕ) : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
        have hstep1 : ((N : ℝ) + 1 + α + 1) / ((N : ℝ) + α + 1) ≤
            1 + 1 / ((N : ℝ) + 1) := by
          have ha1 : 0 < (N : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
          rw [show (N : ℝ) + 1 + α + 1 = ((N : ℝ) + α + 1) + 1 by ring,
            add_div, div_self ha1.ne']
          gcongr
          linarith
        have hstep2 : ((N : ℝ) + 2 * α + 2) / ((N : ℝ) + 1) ≤
            (1 + 1 / ((N : ℝ) + 1)) ^ (2 * α + 1) := by
          rw [show (N : ℝ) + 2 * α + 2 = ((N : ℝ) + 1) + (2 * α + 1) by ring,
            add_div, div_self hNp1.ne', show (2 * α + 1) / ((N : ℝ) + 1) =
              (2 * α + 1) * (1 / ((N : ℝ) + 1)) by ring]
          exact one_add_mul_le_rpow_of_one_le (by positivity) (by linarith)
        have h1N_pos : 0 < 1 + 1 / ((N : ℝ) + 1) := by positivity
        have hstep_prod :
            (((N : ℝ) + 1 + α + 1) / ((N : ℝ) + α + 1)) *
              (((N : ℝ) + 2 * α + 2) / ((N : ℝ) + 1)) ≤
            (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ (2 * α + 2) := by
          calc (((N : ℝ) + 1 + α + 1) / ((N : ℝ) + α + 1)) *
                (((N : ℝ) + 2 * α + 2) / ((N : ℝ) + 1))
              ≤ (1 + 1 / ((N : ℝ) + 1)) * (1 + 1 / ((N : ℝ) + 1)) ^ (2 * α + 1) :=
                mul_le_mul hstep1 hstep2 (by positivity) h1N_pos.le
            _ = (1 + 1 / ((N : ℝ) + 1)) ^ (2 * α + 2) := by
                conv_rhs =>
                  rw [show (2 * α + 2 : ℝ) = 1 + (2 * α + 1) by ring,
                    Real.rpow_add h1N_pos, Real.rpow_one]
            _ = (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ (2 * α + 2) := by
                congr 1; field_simp [hNp1.ne']; ring
        have hS_eq :
            (((N + 1 : ℕ) : ℝ) + α + 1) / (α + 1) *
              (Real.Gamma (((N + 1 : ℕ) : ℝ) + 2 * α + 2) /
                ((((N + 1).factorial : ℕ) : ℝ) * Real.Gamma (2 * α + 2))) =
              ((((N : ℝ) + 1 + α + 1) / ((N : ℝ) + α + 1)) *
                (((N : ℝ) + 2 * α + 2) / ((N : ℝ) + 1))) *
              (((N : ℝ) + α + 1) / (α + 1) *
                (Real.Gamma ((N : ℝ) + 2 * α + 2) /
                  ((N.factorial : ℝ) * Real.Gamma (2 * α + 2)))) := by
          rw [hG_step, hfac, hN1]
          have hNa1 : (N : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
          have hα1 : α + 1 ≠ 0 := by linarith
          have hG2 : Real.Gamma (2 * α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
          have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hNa1, hα1, hG2, hNf, hNp1.ne']
        rw [hS_eq]
        calc _ ≤ (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ (2 * α + 2) *
                ((N : ℝ) + 1) ^ (2 * α + 2) :=
              mul_le_mul hstep_prod ih (by positivity) (by positivity)
          _ = (((N + 1 : ℕ) : ℝ) + 1) ^ (2 * α + 2) := by
              rw [Real.div_rpow hNp2.le hNp1.le,
                div_mul_cancel₀ _ (Real.rpow_pos_of_pos hNp1 _).ne', hN1]
              congr 1; ring
    · simp only [hα0, ↓reduceIte]
      have hα_lt : α < 0 := lt_of_not_ge hα0
      have hp0 : 0 ≤ 2 * α + 1 := by linarith
      have hp1 : 2 * α + 1 ≤ 1 := by linarith
      have hGau := Gamma_add_nat_add_le N hp0 hp1
      rw [show (N : ℝ) + 1 + (2 * α + 1) = (N : ℝ) + 2 * α + 2 by ring] at hGau
      have hG2a3 : 1 ≤ Real.Gamma (2 * α + 3) := one_le_Gamma_of_two_le (by linarith)
      have hden : 1 / 2 ≤ (α + 1) * Real.Gamma (2 * α + 2) := by
        have hrec : Real.Gamma (2 * α + 3) = (2 * α + 2) * Real.Gamma (2 * α + 2) := by
          rw [show 2 * α + 3 = (2 * α + 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
        linarith
      have hfac1 : ((N : ℝ) + α + 1) / ((N : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have hGau_div : Real.Gamma ((N : ℝ) + 2 * α + 2) / (N.factorial : ℝ) ≤
          ((N : ℝ) + 1) ^ (2 * α + 1) :=
        (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hGau)
      have hinv_den : ((α + 1) * Real.Gamma (2 * α + 2))⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
      calc ((N : ℝ) + α + 1) / (α + 1) *
            (Real.Gamma ((N : ℝ) + 2 * α + 2) / ((N.factorial : ℝ) * Real.Gamma (2 * α + 2)))
          = (((N : ℝ) + α + 1) / ((N : ℝ) + 1)) *
              ((N : ℝ) + 1) * (Real.Gamma ((N : ℝ) + 2 * α + 2) / (N.factorial : ℝ)) *
              ((α + 1) * Real.Gamma (2 * α + 2))⁻¹ := by
            have hNp1 : (N : ℝ) + 1 ≠ 0 := by positivity
            have hα1 : α + 1 ≠ 0 := by linarith
            have hG2 : Real.Gamma (2 * α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
            have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hNp1, hα1, hG2, hNf]
        _ ≤ 1 * ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * α + 1) * 2 := by
            have hGnn : 0 ≤ Real.Gamma ((N : ℝ) + 2 * α + 2) / (N.factorial : ℝ) :=
              div_nonneg (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).le
                (by positivity)
            have h12 : ((N : ℝ) + α + 1) / ((N : ℝ) + 1) * ((N : ℝ) + 1) *
                  (Real.Gamma ((N : ℝ) + 2 * α + 2) / (N.factorial : ℝ)) ≤
                1 * ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * α + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (by positivity)) hGau_div hGnn
                (by positivity)
            exact mul_le_mul h12 hinv_den (by positivity) (by positivity)
        _ = 2 * ((N : ℝ) + 1) ^ (2 * α + 2) := by
            rw [one_mul, mul_comm _ 2]
            congr 1
            conv_rhs =>
              rw [show (2 * α + 2 : ℝ) = 1 + (2 * α + 1) by ring,
                Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ) + 1), Real.rpow_one]

/-- **Sharp Christoffel endpoint bound (`-1 / 2 ≤ α`)**: on `[0, 1]`, the normalized shifted
symmetric Jacobi polynomials satisfy
`B(α + 1, α + 1) * ∑_{k ≤ N} (P̃_k^{(α, α)}(x))² / h_k ≤ B_α * (N + 1)^{2α + 2}`,
with `B_α = 1` for `α ≥ 0` and `B_α = 2` for `-1 / 2 ≤ α < 0`. -/
theorem beta_mul_sum_shiftedJacobi_sq_le {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.beta (α + 1) (α + 1) *
        ∑ k ∈ Finset.range (N + 1),
          ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x) ^ 2 /
            shiftedJacobiNormSq (α + 1) (α + 1) k ≤
      (if 0 ≤ α then (1 : ℝ) else 2) * ((N : ℝ) + 1) ^ (2 * α + 2) := by
  have hbeta : 0 ≤ ProbabilityTheory.beta (α + 1) (α + 1) :=
    (ProbabilityTheory.beta_pos (by linarith) (by linarith)).le
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x) ^ 2 /
          shiftedJacobiNormSq (α + 1) (α + 1) k ≤
        ((jacobiPoly ℝ α α k).eval 1) ^ 2 / shiftedJacobiNormSq (α + 1) (α + 1) k := by
    intro k _
    have hns : 0 < shiftedJacobiNormSq (α + 1) (α + 1) k :=
      shiftedJacobiNormSq_pos (by linarith) (by linarith) k
    rw [← sq_abs ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x)]
    gcongr
    exact abs_shiftedJacobiPoly_self_eval_le hα k hx
  calc ProbabilityTheory.beta (α + 1) (α + 1) *
          ∑ k ∈ Finset.range (N + 1),
            ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x) ^ 2 /
              shiftedJacobiNormSq (α + 1) (α + 1) k
      ≤ ProbabilityTheory.beta (α + 1) (α + 1) *
          ∑ k ∈ Finset.range (N + 1),
            ((jacobiPoly ℝ α α k).eval 1) ^ 2 / shiftedJacobiNormSq (α + 1) (α + 1) k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hbeta
    _ ≤ (if 0 ≤ α then (1 : ℝ) else 2) * ((N : ℝ) + 1) ^ (2 * α + 2) :=
        christoffel_endpoint_sum_le hα N

/-- **Individual degree growth bound (`-1 / 2 ≤ α`)**: for every `k : ℕ` and `x ∈ [0, 1]`,
`B(α + 1, α + 1) * (P̃_k^{(α, α)}(x))² / h_k ≤ 8 * (α + 1) * (k + 1)^{2α + 1}`. -/
theorem beta_mul_shiftedJacobi_sq_le {α : ℝ} (hα : -1 / 2 ≤ α) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.beta (α + 1) (α + 1) *
        ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x) ^ 2 /
          shiftedJacobiNormSq (α + 1) (α + 1) k ≤
      8 * (α + 1) * ((k : ℝ) + 1) ^ (2 * α + 1) := by
  have hns : 0 < shiftedJacobiNormSq (α + 1) (α + 1) k :=
    shiftedJacobiNormSq_pos (by linarith) (by linarith) k
  have hbeta : 0 < ProbabilityTheory.beta (α + 1) (α + 1) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hpt :
      ProbabilityTheory.beta (α + 1) (α + 1) *
          ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x) ^ 2 /
            shiftedJacobiNormSq (α + 1) (α + 1) k ≤
        ProbabilityTheory.beta (α + 1) (α + 1) *
          ((jacobiPoly ℝ α α k).eval 1) ^ 2 / shiftedJacobiNormSq (α + 1) (α + 1) k := by
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hbeta.le
    rw [← sq_abs ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x)]
    gcongr
    exact abs_shiftedJacobiPoly_self_eval_le hα k hx
  refine hpt.trans ?_
  rcases eq_or_lt_of_le hα with rfl | hgt
  · rw [beta_mul_eval_one_sq_div_shiftedNormSq_neg_half]
    have hexp : (2 * (-1 / 2 : ℝ) + 1) = 0 := by norm_num
    rw [hexp, Real.rpow_zero, mul_one]
    split_ifs <;> norm_num
  · rw [beta_mul_eval_one_sq_div_shiftedNormSq_gt hgt]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
        Real.one_rpow]
      have hG : Real.Gamma (2 * α + 2) = (2 * α + 1) * Real.Gamma (2 * α + 1) := by
        rw [show 2 * α + 2 = (2 * α + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
      rw [hG, mul_div_mul_right _ _ (Real.Gamma_pos_of_pos (by linarith)).ne', div_self
        (by linarith)]
      linarith
    · have hk_le : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) + 2 * α + 1 := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hS := christoffel_endpoint_sum_le hα k
      rw [Finset.mul_sum] at hS
      simp_rw [← mul_div_assoc, beta_mul_eval_one_sq_div_shiftedNormSq_gt hgt] at hS
      rw [sum_christoffel_term_eq hgt k] at hS
      set S : ℝ := ((k : ℝ) + α + 1) / (α + 1) *
        (Real.Gamma ((k : ℝ) + 2 * α + 2) / ((k.factorial : ℝ) * Real.Gamma (2 * α + 2)))
      have hS_le : S ≤ 2 * ((k : ℝ) + 1) ^ (2 * α + 2) := by
        refine hS.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        split_ifs <;> norm_num
      have hGk2 : Real.Gamma ((k : ℝ) + 2 * α + 2) =
          ((k : ℝ) + 2 * α + 1) * Real.Gamma ((k : ℝ) + 2 * α + 1) := by
        rw [show (k : ℝ) + 2 * α + 2 = ((k : ℝ) + 2 * α + 1) + 1 by ring,
          Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      have hterm_eq :
          (2 * (k : ℝ) + 2 * α + 1) * Real.Gamma ((k : ℝ) + 2 * α + 1) /
              ((k.factorial : ℝ) * Real.Gamma (2 * α + 2)) =
            ((α + 1) * (2 * (k : ℝ) + 2 * α + 1) /
              (((k : ℝ) + α + 1) * ((k : ℝ) + 2 * α + 1))) * S := by
        dsimp [S]; rw [hGk2]
        have hka1 : (k : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hk2a1 : (k : ℝ) + 2 * α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hα1 : α + 1 ≠ 0 := by linarith
        have hG2 : Real.Gamma (2 * α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hka1, hk2a1, hα1, hG2, hkf]
      have hnum_le : 2 * (k : ℝ) + 2 * α + 1 ≤ 2 * ((k : ℝ) + α + 1) := by linarith
      have hα1_nn : 0 ≤ α + 1 := by linarith
      have hka1_pos : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hkp1_pos : 0 < (k : ℝ) + 1 := by positivity
      have hfac_le :
          (α + 1) * (2 * (k : ℝ) + 2 * α + 1) /
              (((k : ℝ) + α + 1) * ((k : ℝ) + 2 * α + 1)) ≤
            4 * (α + 1) / ((k : ℝ) + 1) := by
        have hk2a1_pos : 0 < (k : ℝ) + 2 * α + 1 := by linarith
        calc (α + 1) * (2 * (k : ℝ) + 2 * α + 1) /
                (((k : ℝ) + α + 1) * ((k : ℝ) + 2 * α + 1))
            ≤ (α + 1) * (2 * ((k : ℝ) + α + 1)) /
                (((k : ℝ) + α + 1) * ((k : ℝ) + 2 * α + 1)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnum_le hα1_nn)
                (mul_pos hka1_pos hk2a1_pos).le
          _ ≤ (α + 1) * (2 * ((k : ℝ) + α + 1)) /
                (((k : ℝ) + α + 1) * (((k : ℝ) + 1) / 2)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg hα1_nn (mul_nonneg (by norm_num) hka1_pos.le))
                (mul_pos hka1_pos (half_pos hkp1_pos))
                (mul_le_mul_of_nonneg_left hk_le hka1_pos.le)
          _ = 4 * (α + 1) / ((k : ℝ) + 1) := by
              field_simp [hka1_pos.ne', hkp1_pos.ne']; ring
      have hS_nn : 0 ≤ S := by
        dsimp [S]
        exact mul_nonneg (div_nonneg hka1_pos.le (by linarith))
          (div_nonneg (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
            (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le))
      have h4_nn : 0 ≤ 4 * (α + 1) / ((k : ℝ) + 1) :=
        div_nonneg (mul_nonneg (by norm_num) hα1_nn) hkp1_pos.le
      rw [hterm_eq]
      calc ((α + 1) * (2 * (k : ℝ) + 2 * α + 1) /
              (((k : ℝ) + α + 1) * ((k : ℝ) + 2 * α + 1))) * S
          ≤ (4 * (α + 1) / ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 1) ^ (2 * α + 2)) :=
            mul_le_mul hfac_le hS_le hS_nn h4_nn
        _ = 8 * (α + 1) * ((k : ℝ) + 1) ^ (2 * α + 1) := by
            rw [show (2 * α + 2 : ℝ) = (2 * α + 1) + 1 by ring,
              Real.rpow_add hkp1_pos, Real.rpow_one]
            field_simp [hkp1_pos.ne']; ring

end ChristoffelBounds

/-! ### 3. Gegenbauer–Bessel Fourier Transform on `[-1, 1]` -/

section GegenbauerFourier

private def symmWeight (p t : ℝ) : ℝ := (1 - t) ^ p * (1 + t) ^ p

private def fourierPhase (x : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (Complex.I * (x : ℂ)) ^ j * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))

private lemma hasDerivAt_fourierPhase (x : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fourierPhase x j) (fourierPhase x (j + 1) t) t := by
  have hin : HasDerivAt (fun u : ℝ ↦ (Complex.I * (x : ℂ)) * (u : ℂ))
      (Complex.I * (x : ℂ) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (x : ℂ))
  have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))
      ((Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) t := by
    have hs := (Complex.hasDerivAt_exp ((Complex.I * (x : ℂ)) * (t : ℂ))).scomp t hin
    exact hs.congr_deriv (by ring)
  refine (hexp.const_mul ((Complex.I * (x : ℂ)) ^ j)).congr_deriv ?_
  dsimp [fourierPhase]
  rw [pow_succ']
  ring

private lemma continuous_symmWeight {p : ℝ} (hp : 0 < p) : Continuous (symmWeight p) :=
  (Continuous.rpow_const (continuous_const.sub continuous_id) (fun _ ↦ Or.inr hp.le)).mul
    (Continuous.rpow_const (continuous_const.add continuous_id) (fun _ ↦ Or.inr hp.le))

private lemma symmWeight_eq_one_sub_sq {p t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    symmWeight p t = (1 - t ^ 2) ^ p := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [symmWeight, ← Real.mul_rpow h1 h2]
  congr 1; ring

private lemma intervalIntegrable_symmWeight_mul {p : ℝ} (hp : -1 < p) {Q : ℝ[X]} :
    IntervalIntegrable (fun t : ℝ ↦ symmWeight p t * Q.eval t) volume (-1) 1 :=
  intervalIntegrable_jacobiWeight_mul hp hp (Polynomial.continuous Q).continuousOn

private lemma intervalIntegral_fourierPhase_mul_iteratedDeriv_symmWeight :
    ∀ (k : ℕ) {p : ℝ}, (k : ℝ) - 1 < p → ∀ (x : ℝ) (j : ℕ),
      ∫ t in (-1 : ℝ)..1,
        fourierPhase x j t * ((iteratedDeriv k (symmWeight p) t : ℝ) : ℂ) =
      (-1 : ℂ) ^ k * ∫ t in (-1 : ℝ)..1,
        fourierPhase x (j + k) t * ((symmWeight p t : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    intro p _ x j
    simp [symmWeight]
  | succ k ih =>
    intro p hp x j
    have hp0 : 0 < p - k := by push_cast at hp; linarith
    let Q (m : ℕ) : ℝ[X] :=
      C ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ)) * jacobiPoly ℝ (p - m) (p - m) m
    have hrod (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
        iteratedDeriv m (symmWeight p) t = symmWeight (p - m) t * (Q m).eval t := by
      have h := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv (p - m) (p - m) m ht
      rw [show (p - (m : ℝ)) + m = p by ring, jacobiWeight_def] at h
      have h2m : (-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) *
          ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ)) = 1 := by
        have h2ne : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
        have hs : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← pow_add, ← two_mul]; simp
        calc (-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) *
              ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ))
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
                (((2 : ℝ) ^ m * (m.factorial : ℝ)) / ((2 : ℝ) ^ m * (m.factorial : ℝ))) := by
              ring
          _ = 1 := by rw [hs, div_self h2ne, mul_one]
      have hmul := congrArg (fun z ↦ ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ)) * z) h
      dsimp only [Q, symmWeight]
      rw [eval_mul, eval_C]
      calc iteratedDeriv m (fun t ↦ (1 - t) ^ p * (1 + t) ^ p) t
          = ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ)) *
              ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) *
                iteratedDeriv m (fun t ↦ (1 - t) ^ p * (1 + t) ^ p) t) := by
              rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ)),
                h2m, one_mul]
        _ = ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ)) *
              ((1 - t) ^ (p - m) * (1 + t) ^ (p - m) *
                (jacobiPoly ℝ (p - m) (p - m) m).eval t) := hmul.symm
        _ = (1 - t) ^ (p - m) * (1 + t) ^ (p - m) *
              ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m.factorial : ℝ) *
                (jacobiPoly ℝ (p - m) (p - m) m).eval t) := by ring
    let F : ℝ → ℂ := fun t ↦
      fourierPhase x j t * ((symmWeight (p - k) t * (Q k).eval t : ℝ) : ℂ)
    have hcont_phase (r : ℕ) : Continuous (fourierPhase x r) :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hint_m (m : ℕ) (hm : (m : ℝ) - 1 < p) (r : ℕ) :
        IntervalIntegrable
          (fun t : ℝ ↦ fourierPhase x r t * ((iteratedDeriv m (symmWeight p) t : ℝ) : ℂ))
          volume (-1) 1 := by
      have hi_real : IntervalIntegrable (fun t : ℝ ↦ symmWeight (p - m) t * (Q m).eval t)
          volume (-1) 1 := intervalIntegrable_symmWeight_mul (by linarith)
      have hi_ofReal : IntervalIntegrable
          (fun t : ℝ ↦ ((symmWeight (p - m) t * (Q m).eval t : ℝ) : ℂ)) volume (-1) 1 :=
        ⟨Complex.ofRealCLM.integrable_comp hi_real.1,
          Complex.ofRealCLM.integrable_comp hi_real.2⟩
      have hi_c : IntervalIntegrable
          (fun t : ℝ ↦ fourierPhase x r t * ((symmWeight (p - m) t * (Q m).eval t : ℝ) : ℂ))
          volume (-1) 1 :=
        hi_ofReal.continuousOn_mul (hcont_phase r).continuousOn
      refine hi_c.congr_uIoo fun t ht ↦ ?_
      rw [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [hrod m ht]
    have hint1 := hint_m k (by push_cast at hp ⊢; linarith) (j + 1)
    have hint2 := hint_m (k + 1) hp j
    have hF_cont : ContinuousOn F (Set.Icc (-1) 1) :=
      ((hcont_phase j).mul (Complex.continuous_ofReal.comp
        ((continuous_symmWeight hp0).mul (Polynomial.continuous (Q k))))).continuousOn
    have hF_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F
        (fourierPhase x (j + 1) t * ((iteratedDeriv k (symmWeight p) t : ℝ) : ℂ) +
          fourierPhase x j t * ((iteratedDeriv (k + 1) (symmWeight p) t : ℝ) : ℂ)) t := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have hd_sw : DifferentiableAt ℝ (symmWeight (p - k)) t :=
        ((Real.hasDerivAt_rpow_const (p := p - k) (Or.inl h1t.ne')).comp t
          ((hasDerivAt_id' t).const_sub 1)).differentiableAt.mul
          (((Real.hasDerivAt_rpow_const (p := p - k) (Or.inl ht1.ne')).comp t
            ((hasDerivAt_id' t).const_add 1)).differentiableAt)
      have hdiff_real : DifferentiableAt ℝ (iteratedDeriv k (symmWeight p)) t :=
        (hd_sw.mul ((Q k).hasDerivAt t).differentiableAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hu ↦ hrod k hu)
      have hder_c : HasDerivAt (fun u : ℝ ↦ ((iteratedDeriv k (symmWeight p) u : ℝ) : ℂ))
          ((iteratedDeriv (k + 1) (symmWeight p) t : ℝ) : ℂ) t := by
        have hd : HasDerivAt (iteratedDeriv k (symmWeight p))
            (iteratedDeriv (k + 1) (symmWeight p) t) t := by
          rw [iteratedDeriv_succ]
          exact hdiff_real.hasDerivAt
        exact hd.ofReal_comp
      exact ((hasDerivAt_fourierPhase x j t).mul hder_c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hu ↦ by
          dsimp only [F, Pi.mul_apply]; rw [hrod k hu])
        |>.congr_deriv (by rw [hrod k ht])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hF_cont hF_deriv (hint1.add hint2)
    have hF1 : F 1 = 0 := by simp [F, symmWeight, Real.zero_rpow hp0.ne']
    have hFm1 : F (-1) = 0 := by simp [F, symmWeight, Real.zero_rpow hp0.ne']
    rw [hF1, hFm1, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
    have hneg_int :
        ∫ t in (-1 : ℝ)..1,
          fourierPhase x j t * ((iteratedDeriv (k + 1) (symmWeight p) t : ℝ) : ℂ) =
        -(∫ t in (-1 : ℝ)..1,
          fourierPhase x (j + 1) t * ((iteratedDeriv k (symmWeight p) t : ℝ) : ℂ)) :=
      eq_neg_of_add_eq_zero_right hftc
    rw [hneg_int, ih (by push_cast at hp ⊢; linarith) x (j + 1), pow_succ']
    have hidx : j + 1 + k = j + (k + 1) := by omega
    rw [hidx]; ring

/-- **Gegenbauer–Bessel Fourier integral (`-1 < α`, `0 < x`)**:
`∫_{-1}^1 e^{i x t} (1 - t)^α (1 + t)^α P_m^{(α, α)}(t) dt` equals
`i^m * (√π * 2^{α + 1/2} * Γ(m + α + 1) / m!) * J_{m + α + 1/2}(x) / x^{α + 1/2}`. -/
theorem integral_cexp_mul_jacobiWeight_mul_jacobiPoly {α : ℝ} (hα : -1 < α) (m : ℕ)
    {x : ℝ} (hx : 0 < x) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
        (((1 - t) ^ α * (1 + t) ^ α * (jacobiPoly ℝ α α m).eval t : ℝ) : ℂ) =
      Complex.I ^ m *
        ((Real.sqrt Real.pi * (2 : ℝ) ^ (α + 1 / 2) * Real.Gamma ((m : ℝ) + α + 1) /
          (m.factorial : ℝ) * Real.besselJ ((m : ℝ) + α + 1 / 2) x / x ^ (α + 1 / 2) : ℝ) : ℂ) := by
  have h1 :
      ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
          (((1 - t) ^ α * (1 + t) ^ α * (jacobiPoly ℝ α α m).eval t : ℝ) : ℂ) =
        ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) : ℂ) *
          ∫ t in (-1 : ℝ)..1, fourierPhase x 0 t *
            ((iteratedDeriv m (symmWeight (α + m)) t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne1] with t htn ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 htn
    have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv α α m ⟨ht.1, ht1⟩
    rw [jacobiWeight_def] at hrod
    have hsw_fun : (fun u : ℝ ↦ (1 - u) ^ (α + (m : ℝ)) * (1 + u) ^ (α + (m : ℝ))) =
        symmWeight (α + m) := rfl
    rw [hsw_fun] at hrod
    have hrod_c := congrArg (fun r : ℝ ↦ (r : ℂ)) hrod
    dsimp only [fourierPhase]
    rw [pow_zero, one_mul, hrod_c]
    push_cast; ring
  have hibp := intervalIntegral_fourierPhase_mul_iteratedDeriv_symmWeight m
    (p := α + m) (by linarith) x 0
  have hsign : ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) : ℂ) * (-1 : ℂ) ^ m =
      (((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ : ℝ) := by
    have h1m : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
      rw [← pow_add, ← two_mul]; simp
    push_cast
    calc ((-1 : ℂ) ^ m / ((2 : ℂ) ^ m * (m.factorial : ℂ))) * (-1 : ℂ) ^ m
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((2 : ℂ) ^ m * (m.factorial : ℂ))⁻¹ := by ring
      _ = ((2 : ℂ) ^ m * (m.factorial : ℂ))⁻¹ := by rw [h1m, one_mul]
  rw [h1, hibp, zero_add, ← mul_assoc, hsign]
  have hre_int :
      ∫ t in (-1 : ℝ)..1, fourierPhase x m t * ((symmWeight (α + m) t : ℝ) : ℂ) =
        (Complex.I * (x : ℂ)) ^ m *
          ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (α + m) * Real.cos (x * t) : ℝ) : ℂ) := by
    have hsplit : ∀ t ∈ Set.uIoc (-1 : ℝ) 1,
        fourierPhase x m t * ((symmWeight (α + m) t : ℝ) : ℂ) =
          (Complex.I * (x : ℂ)) ^ m *
            (((1 - t ^ 2) ^ (α + m) * Real.cos (x * t) : ℝ) : ℂ) +
          (Complex.I * (x : ℂ)) ^ m * Complex.I *
            (((1 - t ^ 2) ^ (α + m) * Real.sin (x * t) : ℝ) : ℂ) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hsw : symmWeight (α + m) t = (1 - t ^ 2) ^ (α + m) := by
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · by_cases h0 : α + (m : ℝ) = 0
          · simp [symmWeight, h0]
          · simp [symmWeight, Real.zero_rpow h0]
        · exact symmWeight_eq_one_sub_sq ⟨ht.1, ht1⟩
      dsimp only [fourierPhase]
      rw [hsw]
      have hexp : Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) =
          (Real.cos (x * t) : ℂ) + Complex.I * (Real.sin (x * t) : ℂ) := by
        rw [show Complex.I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [hexp]; push_cast; ring
    have hIcos := intervalIntegrable_poissonBesselJ (ν := (m : ℝ) + α + 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) x
    have hIcos' : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + m) * Real.cos (x * t))
        volume (-1) 1 := by
      rw [show α + (m : ℝ) = (m : ℝ) + α + 1 / 2 - 1 / 2 by ring]
      exact hIcos
    have hIsin : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + m) * Real.sin (x * t))
        volume (-1) 1 := by
      have hw : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + m)) volume (-1) 1 := by
        have hcos0 := intervalIntegrable_poissonBesselJ (ν := (m : ℝ) + α + 1 / 2)
          (by linarith [Nat.cast_nonneg (α := ℝ) m]) 0
        simp only [zero_mul, Real.cos_zero, mul_one] at hcos0
        rw [show α + (m : ℝ) = (m : ℝ) + α + 1 / 2 - 1 / 2 by ring]
        exact hcos0
      exact hw.mul_continuousOn (by fun_prop)
    have hodd : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (α + m) * Real.sin (x * t) = 0 := by
      have hsym := intervalIntegral.integral_comp_neg
        (a := (-1 : ℝ)) (b := 1) (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + m) * Real.sin (x * t))
      rw [show -(1 : ℝ) = -1 by norm_num, neg_neg] at hsym
      simp_rw [neg_sq, mul_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg] at hsym
      linarith
    have hIcos_c : IntervalIntegrable
        (fun t : ℝ ↦ (((1 - t ^ 2) ^ (α + m) * Real.cos (x * t) : ℝ) : ℂ)) volume (-1) 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hIcos'.1, Complex.ofRealCLM.integrable_comp hIcos'.2⟩
    have hIsin_c : IntervalIntegrable
        (fun t : ℝ ↦ (((1 - t ^ 2) ^ (α + m) * Real.sin (x * t) : ℝ) : ℂ)) volume (-1) 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hIsin.1, Complex.ofRealCLM.integrable_comp hIsin.2⟩
    have hc1 := hIcos_c.const_mul ((Complex.I * (x : ℂ)) ^ m)
    have hc2 := hIsin_c.const_mul ((Complex.I * (x : ℂ)) ^ m * Complex.I)
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hsplit),
      intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd]
    simp
  rw [hre_int]
  have hpois := Real.besselJ_eq_poisson_integral (ν := (m : ℝ) + α + 1 / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) hx
  rw [show (m : ℝ) + α + 1 / 2 - 1 / 2 = α + m by ring,
    show (m : ℝ) + α + 1 / 2 + 1 / 2 = (m : ℝ) + α + 1 by ring] at hpois
  have hcoef_ne : (x / 2) ^ ((m : ℝ) + α + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1)) ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos (half_pos hx) _).ne'
      (mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne')
  have hint_cos :
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (α + m) * Real.cos (x * t) =
        Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) / (x / 2) ^ ((m : ℝ) + α + 1 / 2) *
          Real.besselJ ((m : ℝ) + α + 1 / 2) x := by
    set J : ℝ := ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (α + m) * Real.cos (x * t)
    have hpois' : Real.besselJ ((m : ℝ) + α + 1 / 2) x =
        (x / 2) ^ ((m : ℝ) + α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1)) * J :=
      hpois
    rw [hpois']
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hG_ne : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hx2_ne : (x / 2) ^ ((m : ℝ) + α + 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (half_pos hx) _).ne'
    field_simp [hpi_ne, hG_ne, hx2_ne, hcoef_ne]
  rw [hint_cos, mul_pow, show (x : ℂ) ^ m = ((x ^ m : ℝ) : ℂ) by push_cast; rfl]
  trans Complex.I ^ m * ((((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ * x ^ m *
      (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) / (x / 2) ^ ((m : ℝ) + α + 1 / 2) *
        Real.besselJ ((m : ℝ) + α + 1 / 2) x) : ℝ) : ℂ)
  · push_cast; ring
  congr 1
  congr 1
  have hrpow : (x / 2) ^ ((m : ℝ) + α + 1 / 2) =
      (x ^ m / (2 : ℝ) ^ m) * (x ^ (α + 1 / 2) / (2 : ℝ) ^ (α + 1 / 2)) := by
    rw [show (m : ℝ) + α + 1 / 2 = (m : ℝ) + (α + 1 / 2) by ring,
      Real.rpow_add (half_pos hx), Real.rpow_natCast, div_pow, Real.div_rpow hx.le (by norm_num)]
  rw [hrpow]
  have hx0 : x ≠ 0 := hx.ne'
  have hxpow : x ^ (α + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have h2pow : (2 : ℝ) ^ (α + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hx0, hxpow, h2pow, h2m, hmf]

end GegenbauerFourier

/-! ### 4. Shifted Fourier–Jacobi Modulus and Stirling Exponential-Decay Bound -/

section ShiftedFourierBounds

private lemma shiftedJacobiNormSq_self_eq {α : ℝ} (hα : -1 / 2 ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    shiftedJacobiNormSq (α + 1) (α + 1) m =
      Real.Gamma ((m : ℝ) + α + 1) ^ 2 /
        ((m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) * Real.Gamma ((m : ℝ) + 2 * α + 1)) := by
  rw [shiftedJacobiNormSq_def]
  have hpos1 : 0 < (m : ℝ) + 2 * α + 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hch : Ring.choose ((α + 1) + (α + 1) + 2 * m - 2) m =
      Real.Gamma (2 * (m : ℝ) + 2 * α + 1) /
        ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + 2 * α + 1)) := by
    rw [show (α + 1) + (α + 1) + 2 * (m : ℝ) - 2 =
      (m : ℝ) + ((m : ℝ) + 2 * α + 1) - 1 by ring]
    rw [ring_choose_add_sub_one_eq_gamma hpos1 m]
    congr 2; ring
  have hG2 : Real.Gamma ((α + 1) + (α + 1) + 2 * (m : ℝ)) =
      (2 * (m : ℝ) + 2 * α + 1) * Real.Gamma (2 * (m : ℝ) + 2 * α + 1) := by
    rw [show (α + 1) + (α + 1) + 2 * (m : ℝ) = (2 * (m : ℝ) + 2 * α + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith)]
  have hG2m : Real.Gamma (2 * (m : ℝ) + 2 * α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2ma1_pos : 0 < 2 * (m : ℝ) + 2 * α + 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hGam2_ne : Real.Gamma ((m : ℝ) + 2 * α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos hpos1).ne'
  rw [hch, hG2, show (m : ℝ) + (α + 1) = (m : ℝ) + α + 1 by ring, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hmf_ne hGam2_ne) (mul_ne_zero h2ma1_pos.ne' hG2m))
      (mul_ne_zero (mul_ne_zero hmf_ne h2ma1_pos.ne') hGam2_ne)]
  ring

private lemma norm_integral_cexp_mul_shiftedJacobi_pos {α : ℝ} (hα : -1 / 2 ≤ α) {m : ℕ}
    (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    ‖∫ y in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) *
        ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
          Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)‖ =
      Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
        Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma ((m : ℝ) + 2 * α + 1) /
          (m.factorial : ℝ)) *
        |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (n : ℝ))| /
        (Real.pi * (n : ℝ)) ^ (α + 1 / 2) := by
  let I0 := ∫ y in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) *
      ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y : ℝ) : ℂ)
  have hnorm_div :
      ‖∫ y in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) *
          ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
            Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)‖ =
        ‖I0‖ / Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) := by
    have hns : 0 < Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) :=
      Real.sqrt_pos.mpr (shiftedJacobiNormSq_pos (by linarith) (by linarith) m)
    have hcongr :
        (fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) *
          ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
            Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)) =
        fun y : ℝ ↦ (((Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m))⁻¹ : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) *
            ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y : ℝ) : ℂ)) := by
      ext y; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hns.le), inv_mul_eq_div]
  have hsub_eq :
      I0 = (((2 : ℝ) ^ (-(2 * α + 1)) : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (n : ℂ)) *
        ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * ((Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ)) *
          (((1 - u) ^ α * (1 + u) ^ α * (jacobiPoly ℝ α α m).eval u : ℝ) : ℂ) := by
    let F_u : ℝ → ℂ := fun u ↦
      Complex.exp (Complex.I * ((Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ)) *
        (((1 - u) ^ α * (1 + u) ^ α * (jacobiPoly ℝ α α m).eval u : ℝ) : ℂ)
    have hcomp :
        (∫ y in (0 : ℝ)..1, F_u (2 * y - 1)) = (2 : ℝ)⁻¹ • ∫ u in (-1 : ℝ)..1, F_u u := by
      have h := intervalIntegral.integral_comp_mul_sub F_u (a := (0 : ℝ)) (b := 1)
        (by norm_num : (2 : ℝ) ≠ 0) (1 : ℝ)
      rwa [show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num] at h
    have hcongr_y :
        I0 = (((2 : ℝ) ^ (-2 * α) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * (n : ℂ)) *
          ∫ y in (0 : ℝ)..1, F_u (2 * y - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      have hy0 : 0 ≤ y := hy.1.le
      have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
      have hw : y ^ α * (1 - y) ^ α =
          (2 : ℝ) ^ (-2 * α) * ((1 - (2 * y - 1)) ^ α * (1 + (2 * y - 1)) ^ α) := by
        have h1 : 1 - (2 * y - 1) = 2 * (1 - y) := by ring
        have h2 : 1 + (2 * y - 1) = 2 * y := by ring
        rw [h1, h2, Real.mul_rpow (by norm_num) hy1, Real.mul_rpow (by norm_num) hy0]
        have h2a : (2 : ℝ) ^ (-2 * α) * ((2 : ℝ) ^ α * (2 : ℝ) ^ α) = 1 := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            show -2 * α + (α + α) = 0 by ring, Real.rpow_zero]
        calc y ^ α * (1 - y) ^ α = 1 * (y ^ α * (1 - y) ^ α) := (one_mul _).symm
          _ = (2 : ℝ) ^ (-2 * α) * ((2 : ℝ) ^ α * (2 : ℝ) ^ α) * (y ^ α * (1 - y) ^ α) := by
              rw [h2a]
          _ = (2 : ℝ) ^ (-2 * α) * ((2 : ℝ) ^ α * (1 - y) ^ α * ((2 : ℝ) ^ α * y ^ α)) := by
              ring
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) =
            Complex.exp (Real.pi * Complex.I * (n : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi * (n : ℝ) : ℝ) : ℂ) * ((2 * y - 1 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have hpoly : (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y =
          (jacobiPoly ℝ α α m).eval (2 * y - 1) := by
        rw [shiftedJacobiPoly_def, show α + 1 - 1 = α by ring, eval_comp, eval_sub, eval_mul,
          eval_C, eval_X, eval_one]
      dsimp only [F_u]
      rw [hexp, hw, hpoly]
      push_cast; ring
    rw [hcongr_y, hcomp, Complex.real_smul]
    have hpow : (2 : ℝ) ^ (-2 * α) * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(2 * α + 1)) := by
      rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc (((2 : ℝ) ^ (-2 * α) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * (n : ℂ)) *
          (((2 : ℝ)⁻¹ : ℝ) * ∫ u in (-1 : ℝ)..1, F_u u)
        = ((((2 : ℝ) ^ (-2 * α) * (2 : ℝ)⁻¹ : ℝ) : ℂ)) *
            Complex.exp (Real.pi * Complex.I * (n : ℂ)) * ∫ u in (-1 : ℝ)..1, F_u u := by
          push_cast; ring
      _ = (((2 : ℝ) ^ (-(2 * α + 1)) : ℝ) : ℂ) *
            Complex.exp (Real.pi * Complex.I * (n : ℂ)) * ∫ u in (-1 : ℝ)..1, F_u u := by
          rw [hpow]
  have hpi_n : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos (Nat.cast_pos.mpr hn)
  have hfour := integral_cexp_mul_jacobiWeight_mul_jacobiPoly (by linarith : -1 < α) m hpi_n
  rw [hnorm_div, hsub_eq, hfour]
  have hnorm_phase : ‖Complex.exp (Real.pi * Complex.I * (n : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I * (n : ℂ) = ((Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_2 : ‖(((2 : ℝ) ^ (-(2 * α + 1)) : ℝ) : ℂ)‖ = (2 : ℝ) ^ (-(2 * α + 1)) := by
    have h := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(2 * α + 1))
    rw [Complex.norm_real, Real.norm_of_nonneg h]
  have hnorm_I : ‖Complex.I ^ m‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
  rw [norm_mul, norm_mul, norm_mul, hnorm_2, hnorm_phase, mul_one, hnorm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  rw [shiftedJacobiNormSq_self_eq hα hm]
  have hGam_pos : 0 < Real.Gamma ((m : ℝ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2ma1_pos : 0 < 2 * (m : ℝ) + 2 * α + 1 := by linarith
  have hGam2_pos : 0 < Real.Gamma ((m : ℝ) + 2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hden_pos : 0 < (m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) *
      Real.Gamma ((m : ℝ) + 2 * α + 1) := mul_pos (mul_pos hmf_pos h2ma1_pos) hGam2_pos
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hGam_pos.le]
  have h2pow : (2 : ℝ) ^ (-(2 * α + 1)) * (2 : ℝ) ^ (α + 1 / 2) = (2 : ℝ) ^ (-(α + 1 / 2)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  have habs_simp :
      |Real.sqrt Real.pi * (2 : ℝ) ^ (α + 1 / 2) * Real.Gamma ((m : ℝ) + α + 1) /
          (m.factorial : ℝ) * Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (n : ℝ)) /
          (Real.pi * (n : ℝ)) ^ (α + 1 / 2)| =
        Real.sqrt Real.pi * (2 : ℝ) ^ (α + 1 / 2) * Real.Gamma ((m : ℝ) + α + 1) /
          (m.factorial : ℝ) * |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (n : ℝ))| /
          (Real.pi * (n : ℝ)) ^ (α + 1 / 2) := by
    have hcpos : 0 ≤ Real.sqrt Real.pi * (2 : ℝ) ^ (α + 1 / 2) *
        Real.Gamma ((m : ℝ) + α + 1) / (m.factorial : ℝ) := by positivity
    have hdpos : 0 ≤ (Real.pi * (n : ℝ)) ^ (α + 1 / 2) := Real.rpow_nonneg hpi_n.le _
    rw [abs_div, abs_of_nonneg hdpos, abs_mul, abs_of_nonneg hcpos]
  rw [habs_simp]
  have hsqrt_m : Real.sqrt ((m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) *
      Real.Gamma ((m : ℝ) + 2 * α + 1)) / (m.factorial : ℝ) =
      Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma ((m : ℝ) + 2 * α + 1) /
        (m.factorial : ℝ)) := by
    rw [Real.sqrt_div (mul_nonneg h2ma1_pos.le hGam2_pos.le),
      div_eq_div_iff hmf_pos.ne' (Real.sqrt_pos.mpr hmf_pos).ne']
    rw [mul_assoc (m.factorial : ℝ), Real.sqrt_mul hmf_pos.le,
      mul_assoc (Real.sqrt (m.factorial : ℝ)),
      mul_comm (Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma ((m : ℝ) + 2 * α + 1))),
      ← mul_assoc (Real.sqrt (m.factorial : ℝ)), Real.mul_self_sqrt hmf_pos.le]
    ring
  set D : ℝ := Real.sqrt ((m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) *
    Real.Gamma ((m : ℝ) + 2 * α + 1))
  have hsqrt_ne : D ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have hpin_pow : (Real.pi * (n : ℝ)) ^ (α + 1 / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hpi_n _).ne'
  have hRHS_eq :
      Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
          Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma ((m : ℝ) + 2 * α + 1) /
            (m.factorial : ℝ)) *
          |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (n : ℝ))| /
          (Real.pi * (n : ℝ)) ^ (α + 1 / 2) *
        (Real.Gamma ((m : ℝ) + α + 1) / D) =
      (2 : ℝ) ^ (-(2 * α + 1)) *
        (Real.sqrt Real.pi * (2 : ℝ) ^ (α + 1 / 2) * Real.Gamma ((m : ℝ) + α + 1) /
          (m.factorial : ℝ) * |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (n : ℝ))| /
          (Real.pi * (n : ℝ)) ^ (α + 1 / 2)) := by
    rw [← hsqrt_m, ← h2pow]
    field_simp [hsqrt_ne, hmf_pos.ne', hpin_pow]
  exact div_eq_of_eq_mul (div_ne_zero hGam_pos.ne' hsqrt_ne) hRHS_eq.symm

/-- **Exact shifted Fourier–Jacobi modulus (`-1 / 2 ≤ α`, `m ≥ 1`, `k ≠ 0`)**:
the `k`-th Fourier coefficient on `[0, 1]` of the normalized shifted symmetric Jacobi polynomial
has exact modulus expressed in terms of `Real.besselJ (m + α + 1 / 2) (π * |k|)`. -/
theorem norm_integral_cexp_mul_shiftedJacobi_eq {α : ℝ} (hα : -1 / 2 ≤ α) {m : ℕ} (hm : 1 ≤ m)
    {k : ℤ} (hk : k ≠ 0) :
    ‖∫ y in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
        ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
          Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)‖ =
      Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
        Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma ((m : ℝ) + 2 * α + 1) /
          (m.factorial : ℝ)) *
        |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (k.natAbs : ℝ))| /
        (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) := by
  have hk_nat : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
  rcases Int.natAbs_eq k with hpos | hneg
  · rw [hpos]
    exact norm_integral_cexp_mul_shiftedJacobi_pos hα hm hk_nat
  · have hconj :
        (∫ y in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
            ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
              Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)) =
          starRingEnd ℂ (∫ y in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I * ((k.natAbs : ℕ) : ℂ) * (y : ℂ)) *
              ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
                Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y _ ↦ ?_)
      simp only [map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_conj]
      congr 2
      conv_lhs => rw [hneg, Int.cast_neg, Int.cast_natCast]
      ring
    rw [hconj, Complex.norm_conj]
    exact norm_integral_cexp_mul_shiftedJacobi_pos hα hm hk_nat

/-- **Stirling–Bessel Fourier–Jacobi decay (`-1 / 2 ≤ α`, `m ≥ 1`, `k : ℤ`)**:
`‖∫_0^1 e^{2π i k y} y^α (1-y)^α p_m^{(α, α)}(y) dy‖ ≤ exp(37/24) * (e π |k| / (2(m+1)))^m`. -/
theorem norm_integral_cexp_mul_shiftedJacobi_le {α : ℝ} (hα : -1 / 2 ≤ α) {m : ℕ} (hm : 1 ≤ m)
    (k : ℤ) :
    ‖∫ y in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
        ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
          Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)‖ ≤
      Real.exp (37 / 24) *
        (Real.exp 1 * Real.pi * |(k : ℝ)| / (2 * ((m : ℝ) + 1))) ^ m := by
  by_cases hk : k = 0
  · subst hk
    have hzero :
        ∫ y in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (y : ℂ)) *
            ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
              Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ) = 0 := by
      have hre :
          (fun y : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (y : ℂ)) *
              ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
                Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ)) =
          fun y : ℝ ↦ ((y ^ α * (1 - y) ^ α *
            (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
            Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ) := by
        ext y; simp
      rw [hre, intervalIntegral.integral_ofReal]
      have horth := integral_Icc_shiftedJacobiPoly_mul_eq_zero
        (a := α + 1) (b := α + 1) (by linarith) (by linarith) (m := 0) (n := m) (by omega)
      simp only [shiftedJacobiPoly_zero, eval_one, mul_one, show (α + 1) - 1 = α by ring] at horth
      have hint0 :
          ∫ y in (0 : ℝ)..1, y ^ α * (1 - y) ^ α *
            (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
        exact horth
      have hdiv :
          (∫ y in (0 : ℝ)..1, y ^ α * (1 - y) ^ α *
            (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
            Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m)) = 0 := by
        rw [intervalIntegral.integral_div, hint0, zero_div]
      rw [hdiv]; rfl
    rw [hzero, norm_zero]
    positivity
  · rw [norm_integral_cexp_mul_shiftedJacobi_eq hα hm hk]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have hpin : 0 < Real.pi * (k.natAbs : ℝ) := mul_pos Real.pi_pos (Nat.cast_pos.mpr hk1)
    have hbes := Real.abs_besselJ_le_div_Gamma (ν := (m : ℝ) + α + 1 / 2)
      (by linarith) hpin
    rw [show (m : ℝ) + α + 1 / 2 + 1 = (m : ℝ) + α + 3 / 2 by ring] at hbes
    set t₁ : ℝ := (m : ℝ) + 2 * α + 1
    set t₂ : ℝ := (m : ℝ) + 1
    set t₃ : ℝ := (m : ℝ) + α + 3 / 2
    have ht1 : 1 ≤ t₁ := by dsimp [t₁]; linarith
    have ht2 : 2 ≤ t₂ := by dsimp [t₂]; linarith
    have ht3 : 2 ≤ t₃ := by dsimp [t₃]; linarith
    have ht1_pos : 0 < t₁ := by linarith
    have ht2_pos : 0 < t₂ := by linarith
    have ht3_pos : 0 < t₃ := by linarith
    have h2ma1_pos : 0 < 2 * (m : ℝ) + 2 * α + 1 := by linarith
    have hG1 := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp (t := t₁) ht1_pos
    have hG2 := Real.sqrt_two_pi_mul_rpow_lt_Gamma (t := t₂) ht2_pos
    have hG3 := Real.sqrt_two_pi_mul_rpow_lt_Gamma (t := t₃) ht3_pos
    have hG2_eq : Real.Gamma t₂ = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial m
    rw [hG2_eq] at hG2
    have h12 : Real.exp (1 / (12 * t₁)) ≤ Real.exp (1 / 12) := by
      apply Real.exp_le_exp.mpr
      have : 12 ≤ 12 * t₁ := by linarith
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) this
    have hG1' : Real.Gamma t₁ ≤ Real.sqrt (2 * Real.pi) * t₁ ^ (t₁ - 1 / 2) *
        Real.exp (-t₁) * Real.exp (1 / 12) := by
      refine hG1.le.trans ?_
      exact mul_le_mul_of_nonneg_left h12 (by positivity)
    have h2m_le : 2 * (m : ℝ) + 2 * α + 1 ≤ 2 * t₃ := by dsimp [t₃]; linarith
    have hsq_in :
        (2 * (m : ℝ) + 2 * α + 1) * Real.Gamma t₁ / (m.factorial : ℝ) ≤
          2 * t₃ * (t₁ ^ (t₁ - 1 / 2) / t₂ ^ (t₂ - 1 / 2)) * Real.exp (t₂ - t₁ + 1 / 12) := by
      have hG12 : Real.Gamma t₁ / (m.factorial : ℝ) ≤
          (Real.sqrt (2 * Real.pi) * t₁ ^ (t₁ - 1 / 2) * Real.exp (-t₁) * Real.exp (1 / 12)) /
            (Real.sqrt (2 * Real.pi) * t₂ ^ (t₂ - 1 / 2) * Real.exp (-t₂)) :=
        div_le_div₀ (by positivity) hG1' (by positivity) hG2.le
      have hsimp_r :
          (Real.sqrt (2 * Real.pi) * t₁ ^ (t₁ - 1 / 2) * Real.exp (-t₁) * Real.exp (1 / 12)) /
            (Real.sqrt (2 * Real.pi) * t₂ ^ (t₂ - 1 / 2) * Real.exp (-t₂)) =
            (t₁ ^ (t₁ - 1 / 2) / t₂ ^ (t₂ - 1 / 2)) * Real.exp (t₂ - t₁ + 1 / 12) := by
        have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [Real.exp_add, Real.exp_sub, Real.exp_neg t₁, Real.exp_neg t₂]
        field_simp [hsp, (Real.exp_pos t₁).ne', (Real.exp_pos t₂).ne']
      rw [hsimp_r] at hG12
      calc (2 * (m : ℝ) + 2 * α + 1) * Real.Gamma t₁ / (m.factorial : ℝ)
          = (2 * (m : ℝ) + 2 * α + 1) * (Real.Gamma t₁ / (m.factorial : ℝ)) := by ring
        _ ≤ (2 * t₃) * ((t₁ ^ (t₁ - 1 / 2) / t₂ ^ (t₂ - 1 / 2)) *
              Real.exp (t₂ - t₁ + 1 / 12)) :=
            mul_le_mul h2m_le hG12 (by positivity) (by positivity)
        _ = 2 * t₃ * (t₁ ^ (t₁ - 1 / 2) / t₂ ^ (t₂ - 1 / 2)) * Real.exp (t₂ - t₁ + 1 / 12) := by
            ring
    have hsqrt_bnd :
        Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma t₁ / (m.factorial : ℝ)) ≤
          Real.sqrt 2 * t₃ ^ (1 / 2 : ℝ) *
            (t₁ ^ ((t₁ - 1 / 2) / 2) / t₂ ^ ((t₂ - 1 / 2) / 2)) *
            Real.exp ((t₂ - t₁ + 1 / 12) / 2) := by
      refine (Real.sqrt_le_sqrt hsq_in).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
      simp_rw [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul ht1_pos.le, ← Real.rpow_mul ht2_pos.le, ← Real.exp_mul]
      ring_nf
    have hstep_bessel :
        Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
          Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma t₁ / (m.factorial : ℝ)) *
          |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (k.natAbs : ℝ))| /
          (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) ≤
          (2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) *
            (t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1))) *
            Real.exp (m + 37 / 24) * (Real.pi * (k.natAbs : ℝ)) ^ m := by
      have hdiv_G3 :
          |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (k.natAbs : ℝ))| /
            (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) ≤
            (2 : ℝ) ^ (-((m : ℝ) + α + 1 / 2)) * (Real.pi * (k.natAbs : ℝ)) ^ m /
              (Real.sqrt (2 * Real.pi) * t₃ ^ (t₃ - 1 / 2) * Real.exp (-t₃)) := by
        have hb1 : |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (k.natAbs : ℝ))| /
              (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) ≤
            ((Real.pi * (k.natAbs : ℝ) / 2) ^ ((m : ℝ) + α + 1 / 2) / Real.Gamma t₃) /
              (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) :=
          div_le_div_of_nonneg_right hbes (by positivity)
        have hsimp :
            ((Real.pi * (k.natAbs : ℝ) / 2) ^ ((m : ℝ) + α + 1 / 2) / Real.Gamma t₃) /
              (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) =
            (2 : ℝ) ^ (-((m : ℝ) + α + 1 / 2)) * (Real.pi * (k.natAbs : ℝ)) ^ m /
              Real.Gamma t₃ := by
          rw [Real.div_rpow hpin.le (by norm_num),
            show (m : ℝ) + α + 1 / 2 = (m : ℝ) + (α + 1 / 2) by ring,
            Real.rpow_add hpin, Real.rpow_natCast, Real.rpow_neg (by norm_num)]
          have hpn : (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos hpin _).ne'
          have h2p : (2 : ℝ) ^ ((m : ℝ) + (α + 1 / 2)) ≠ 0 :=
            (Real.rpow_pos_of_pos (by norm_num) _).ne'
          field_simp [hpn, h2p]
        rw [hsimp] at hb1
        exact hb1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hG3.le)
      have hmul_left :
          Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
            Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma t₁ / (m.factorial : ℝ)) ≤
          Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
            (Real.sqrt 2 * t₃ ^ (1 / 2 : ℝ) *
              (t₁ ^ ((t₁ - 1 / 2) / 2) / t₂ ^ ((t₂ - 1 / 2) / 2)) *
              Real.exp ((t₂ - t₁ + 1 / 12) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_bnd (by positivity)
      have hcomb := mul_le_mul hmul_left hdiv_G3 (by positivity) (by positivity)
      have hrewrite :
          Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
              Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma t₁ / (m.factorial : ℝ)) *
              |Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (k.natAbs : ℝ))| /
              (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2) =
            Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
              Real.sqrt ((2 * (m : ℝ) + 2 * α + 1) * Real.Gamma t₁ / (m.factorial : ℝ)) *
              (|Real.besselJ ((m : ℝ) + α + 1 / 2) (Real.pi * (k.natAbs : ℝ))| /
                (Real.pi * (k.natAbs : ℝ)) ^ (α + 1 / 2)) := by ring
      rw [hrewrite]
      refine hcomb.trans_eq ?_
      have hpi_cancel : Real.sqrt Real.pi * Real.sqrt 2 / Real.sqrt (2 * Real.pi) = 1 := by
        rw [← Real.sqrt_mul Real.pi_pos.le, mul_comm Real.pi 2]
        exact div_self (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2_combine : (2 : ℝ) ^ (-(α + 1 / 2)) * (2 : ℝ) ^ (-((m : ℝ) + α + 1 / 2)) =
          (2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have ht3_combine : t₃ ^ (1 / 2 : ℝ) / t₃ ^ (t₃ - 1 / 2) = t₃ ^ (-(t₃ - 1)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg ht3_pos.le, ← Real.rpow_add ht3_pos]
        congr 1; ring
      have hexp_combine : Real.exp ((t₂ - t₁ + 1 / 12) / 2) / Real.exp (-t₃) =
          Real.exp (m + 37 / 24) := by
        rw [← Real.exp_sub]
        congr 1; dsimp [t₁, t₂, t₃]; ring
      have hdiv_t2 : (t₂ ^ ((t₂ - 1 / 2) / 2))⁻¹ = t₂ ^ (-((t₂ - 1 / 2) / 2)) :=
        (Real.rpow_neg ht2_pos.le _).symm
      calc Real.sqrt Real.pi * (2 : ℝ) ^ (-(α + 1 / 2)) *
            (Real.sqrt 2 * t₃ ^ (1 / 2 : ℝ) *
              (t₁ ^ ((t₁ - 1 / 2) / 2) / t₂ ^ ((t₂ - 1 / 2) / 2)) *
              Real.exp ((t₂ - t₁ + 1 / 12) / 2)) *
            ((2 : ℝ) ^ (-((m : ℝ) + α + 1 / 2)) * (Real.pi * (k.natAbs : ℝ)) ^ m /
              (Real.sqrt (2 * Real.pi) * t₃ ^ (t₃ - 1 / 2) * Real.exp (-t₃)))
          = (Real.sqrt Real.pi * Real.sqrt 2 / Real.sqrt (2 * Real.pi)) *
              ((2 : ℝ) ^ (-(α + 1 / 2)) * (2 : ℝ) ^ (-((m : ℝ) + α + 1 / 2))) *
              (t₁ ^ ((t₁ - 1 / 2) / 2) * (t₂ ^ ((t₂ - 1 / 2) / 2))⁻¹ *
                (t₃ ^ (1 / 2 : ℝ) / t₃ ^ (t₃ - 1 / 2))) *
              (Real.exp ((t₂ - t₁ + 1 / 12) / 2) / Real.exp (-t₃)) *
              (Real.pi * (k.natAbs : ℝ)) ^ m := by ring
        _ = (2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) *
              (t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1))) *
              Real.exp (m + 37 / 24) * (Real.pi * (k.natAbs : ℝ)) ^ m := by
            rw [hpi_cancel, one_mul, h2_combine, hdiv_t2, ht3_combine, hexp_combine]
    have ht12_le : t₁ * t₂ ≤ t₃ ^ 2 := by
      dsimp [t₁, t₂, t₃]
      nlinarith [sq_nonneg (α + 1), hm1]
    have ht1_le : t₁ ≤ 2 * t₃ := by dsimp [t₁, t₃]; linarith
    have hexp_m : Real.exp ((m : ℝ) + 37 / 24) = Real.exp (37 / 24) * Real.exp 1 ^ m := by
      rw [Real.exp_add, mul_comm (Real.exp m), ← exp_natCast_mul, mul_one]
    have hpow_bnd :
        (2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) *
          (t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1))) ≤
          (2 * ((m : ℝ) + 1)) ^ (-((m : ℝ))) := by
      have h1 : (t₁ - 1 / 2) / 2 = ((m : ℝ) / 2 - 1 / 4) + (α + 1 / 2) := by dsimp [t₁]; ring
      have h2 : -((t₂ - 1 / 2) / 2) + (m : ℝ) = (m : ℝ) / 2 - 1 / 4 := by dsimp [t₂]; ring
      have ht1_split : t₁ ^ ((t₁ - 1 / 2) / 2) =
          t₁ ^ ((m : ℝ) / 2 - 1 / 4) * t₁ ^ (α + 1 / 2) := by
        rw [h1, Real.rpow_add ht1_pos]
      have ht2_split : t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₂ ^ (m : ℝ) =
          t₂ ^ ((m : ℝ) / 2 - 1 / 4) := by
        rw [← Real.rpow_add ht2_pos, h2]
      have hfactor :
          t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1)) * t₂ ^ (m : ℝ) =
            (t₁ * t₂) ^ ((m : ℝ) / 2 - 1 / 4) * t₁ ^ (α + 1 / 2) * t₃ ^ (-(t₃ - 1)) := by
        calc t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1)) * t₂ ^ (m : ℝ)
            = (t₁ ^ ((m : ℝ) / 2 - 1 / 4) * t₁ ^ (α + 1 / 2)) *
                (t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₂ ^ (m : ℝ)) * t₃ ^ (-(t₃ - 1)) := by
              rw [ht1_split]; ring
          _ = (t₁ ^ ((m : ℝ) / 2 - 1 / 4) * t₂ ^ ((m : ℝ) / 2 - 1 / 4)) *
                t₁ ^ (α + 1 / 2) * t₃ ^ (-(t₃ - 1)) := by
              rw [ht2_split]; ring
          _ = (t₁ * t₂) ^ ((m : ℝ) / 2 - 1 / 4) * t₁ ^ (α + 1 / 2) * t₃ ^ (-(t₃ - 1)) := by
              rw [Real.mul_rpow ht1_pos.le ht2_pos.le]
      have hmain :
          t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1)) * t₂ ^ (m : ℝ) ≤
            (2 : ℝ) ^ (α + 1 / 2) := by
        rw [hfactor]
        have hA : (t₁ * t₂) ^ ((m : ℝ) / 2 - 1 / 4) ≤ (t₃ ^ 2) ^ ((m : ℝ) / 2 - 1 / 4) :=
          Real.rpow_le_rpow (mul_nonneg ht1_pos.le ht2_pos.le) ht12_le (by linarith)
        have hB : t₁ ^ (α + 1 / 2) ≤ (2 * t₃) ^ (α + 1 / 2) :=
          Real.rpow_le_rpow ht1_pos.le ht1_le (by linarith)
        have hAB := mul_le_mul hA hB (by positivity) (by positivity)
        have hABC := mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg ht3_pos.le (-(t₃ - 1)))
        refine hABC.trans ?_
        rw [← Real.rpow_natCast t₃ 2, ← Real.rpow_mul ht3_pos.le,
          Real.mul_rpow (by norm_num) ht3_pos.le]
        have hpow_t3 : t₃ ^ ((2 : ℕ) * ((m : ℝ) / 2 - 1 / 4)) * t₃ ^ (α + 1 / 2) *
            t₃ ^ (-(t₃ - 1)) ≤ 1 := by
          rw [← Real.rpow_add ht3_pos, ← Real.rpow_add ht3_pos]
          have hz : (↑(2 : ℕ) : ℝ) * ((m : ℝ) / 2 - 1 / 4) + (α + 1 / 2) + -(t₃ - 1) =
              -(1 / 2 : ℝ) := by
            dsimp [t₃]; ring
          rw [hz]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        calc t₃ ^ ((2 : ℕ) * ((m : ℝ) / 2 - 1 / 4)) * ((2 : ℝ) ^ (α + 1 / 2) * t₃ ^ (α + 1 / 2)) *
              t₃ ^ (-(t₃ - 1))
            = (2 : ℝ) ^ (α + 1 / 2) *
                (t₃ ^ ((2 : ℕ) * ((m : ℝ) / 2 - 1 / 4)) * t₃ ^ (α + 1 / 2) * t₃ ^ (-(t₃ - 1))) := by
              ring
          _ ≤ (2 : ℝ) ^ (α + 1 / 2) * 1 :=
              mul_le_mul_of_nonneg_left hpow_t3 (by positivity)
          _ = (2 : ℝ) ^ (α + 1 / 2) := mul_one _
      have hdiv_t2 :
          t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1)) ≤
            (2 : ℝ) ^ (α + 1 / 2) * t₂ ^ (-(m : ℝ)) := by
        have ht2_pow_pos : 0 < t₂ ^ (m : ℝ) := Real.rpow_pos_of_pos ht2_pos _
        have hdiv := (le_div_iff₀ ht2_pow_pos).mpr hmain
        conv_rhs at hdiv => rw [div_eq_mul_inv, ← Real.rpow_neg ht2_pos.le (m : ℝ)]
        exact hdiv
      have h2_le_one : (2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) * (2 : ℝ) ^ (α + 1 / 2) ≤
          (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) *
            (t₁ ^ ((t₁ - 1 / 2) / 2) * t₂ ^ (-((t₂ - 1 / 2) / 2)) * t₃ ^ (-(t₃ - 1)))
          ≤ (2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) * ((2 : ℝ) ^ (α + 1 / 2) * t₂ ^ (-(m : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_t2 (by positivity)
        _ = ((2 : ℝ) ^ (-(m : ℝ) - 2 * α - 1) * (2 : ℝ) ^ (α + 1 / 2)) * t₂ ^ (-(m : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * t₂ ^ (-(m : ℝ)) :=
            mul_le_mul_of_nonneg_right h2_le_one (by positivity)
        _ = (2 * ((m : ℝ) + 1)) ^ (-(m : ℝ)) := by
            rw [← Real.mul_rpow (by norm_num) ht2_pos.le]
    refine (hstep_bessel.trans_eq (mul_assoc _ _ _)).trans ?_
    have hmul_rhs := mul_le_mul_of_nonneg_right hpow_bnd
      (mul_nonneg (Real.exp_pos ((m : ℝ) + 37 / 24)).le
        (pow_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) k.natAbs)) m))
    refine hmul_rhs.trans_eq ?_
    have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rcases Int.natAbs_eq k with hk' | hk'
      · rw [hk']; simp
      · rw [hk']; simp
    rw [hexp_m, hk_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, mul_pow, mul_pow,
      div_eq_mul_inv]
    ring

end ShiftedFourierBounds

end Polynomial
