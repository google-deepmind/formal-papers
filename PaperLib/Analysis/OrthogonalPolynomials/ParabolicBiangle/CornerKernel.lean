module

public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Corner Reproducing Kernels on the Parabolic Biangle

This module establishes the univariate Jacobi integral representations of the partial-sum and
Cesàro $(C, \delta)$ reproducing kernels on the parabolic biangle anchored at the corner
$\mathbf{e}_0 = (1, 1)$, via a terminating ${}_3F_2$ Pfaff–Saalschütz reduction and polynomial
moment comparison, proved completely under standard Lean axioms.

## Main declarations

* `ParabolicBiangle.parabolicCornerArg`, `ParabolicBiangle.parabolicCornerArg_mem_Icc`, and
  `ParabolicBiangle.parabolicBasisFun_corner_ne_zero`: the corner kernel argument mapping
  $\Pi \times [-1, 1]$ into $[-1, 1]$ and endpoint nonvanishing at $(1, 1)$.
* `ParabolicBiangle.parabolicSumKernel_corner_eq` and
  `ParabolicBiangle.parabolicCesaroKernel_corner_eq`: closed univariate Jacobi integral formulas
  for $\mathbf{K}_n^{a,b}((1, 1), x)$ and $\mathbf{K}_n^{a,b;\delta}((1, 1), x)$ on $\Pi$.

## References

* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset Hypergeometric MeasureTheory Polynomial
open scoped Nat Topology ENNReal

namespace ParabolicBiangle

local notation "ascP" => ascPochhammer ℝ
local notation "descP" => descPochhammer ℝ
local notation "poch(" k ", " x ")" => Polynomial.eval x (ascPochhammer ℝ k)
local notation "ap(" k ", " p ")" => Polynomial.comp (ascPochhammer ℝ k) p
local notation "JP" => jacobiPoly ℝ
local notation "JB" => jacobiBetaConst
local notation "JN" => normalizedJacobiNormSq
local notation "JWC" => jacobiWeightNormConst
local notation "JW" => jacobiWeight
local notation "GW" => gegenbauerWeightConst
local notation "Γ" => Real.Gamma
local notation "MC" => MvPolynomial.C
local notation "MX" => MvPolynomial.X
local notation "ME" => MvPolynomial.eval

section CornerArgumentAndEndpoint

/-- Argument `1 - (1 - t ^ 2) * (1 - x.1) - (1 / 2) * (1 - t) ^ 2 * (1 - x.2)` of the univariate
Jacobi representation of the corner kernel on `parabolicBiangle`. -/
def parabolicCornerArg (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  1 - (1 - t ^ 2) * (1 - x.1) - (1 / 2 : ℝ) * (1 - t) ^ 2 * (1 - x.2)

/-- Definitional unfolding of `parabolicCornerArg`. -/
theorem parabolicCornerArg_def (x : ℝ × ℝ) (t : ℝ) : parabolicCornerArg x t =
    1 - (1 - t ^ 2) * (1 - x.1) - (1 / 2 : ℝ) * (1 - t) ^ 2 * (1 - x.2) := (rfl)

@[simp] theorem parabolicCornerArg_corner_left (t : ℝ) :
    parabolicCornerArg parabolicCorner t = 1 := by rw [parabolicCornerArg_def]; simp

/-- For `x ∈ parabolicBiangle` and `t ∈ Set.Icc (-1) 1`, the argument `parabolicCornerArg x t`
lies in `Set.Icc (-1) 1`. -/
theorem parabolicCornerArg_mem_Icc {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : parabolicCornerArg x t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx1 := fst_mem_Icc_of_mem_parabolicBiangle hx
  rcases mem_parabolicBiangle_iff.mp hx with ⟨hx_lo, hx_hi⟩; set v : ℝ := (1 + t) / 2
  refine ⟨?_, ?_⟩
  · have hid : 1 + parabolicCornerArg x t =
        2 * (v + (1 - v) * x.1) ^ 2 + 2 * (1 - v) ^ 2 * (x.2 - x.1 ^ 2) := by
      dsimp only [v]; rw [parabolicCornerArg_def]; ring
    linarith [mul_nonneg two_pos.le (sq_nonneg (v + (1 - v) * x.1)),
      mul_nonneg (mul_nonneg two_pos.le (sq_nonneg (1 - v))) (sub_nonneg.mpr hx_lo)]
  · rw [parabolicCornerArg_def]
    linarith [mul_nonneg (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2) (sub_nonneg.mpr hx1.2),
      mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 - t) ^ 2) (sub_nonneg.mpr hx_hi)]

private lemma ae_ne_one : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp

private lemma gamma_add_nat {x : ℝ} (hx : 0 < x) (m : ℕ) : Γ (x + m) = poch(m, x) * Γ x := by
  rw [← Real.Gamma_add_nat_div_Gamma_eq x fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k],
    div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']

private lemma ring_choose_add_nat_eq (s : ℝ) (n : ℕ) :
    Ring.choose (s + n) n = poch(n, s + 1) / (n ! : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm]
  have h : (n ! : ℝ) * Ring.multichoose (s + 1) n = (ascPochhammer ℕ n).smeval (s + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (s + 1) n
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h
  rwa [show s + 1 + (n : ℝ) - 1 = s + n by ring] at h

/-- Nonvanishing of `parabolicBasisFun a b k n parabolicCorner` for `-1 < a` and `-1 / 2 < b`. -/
theorem parabolicBasisFun_corner_ne_zero {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (k n : ℕ) :
    parabolicBasisFun a b k n parabolicCorner ≠ 0 := by
  rw [parabolicBasisFun_def, parabolicCorner_fst, parabolicCorner_snd, Real.sqrt_one, div_one,
    Real.one_rpow, mul_one, show (1 : ℝ) - 2 * 1 = -1 by ring, eval_neg_one_jacobiPoly,
    eval_one_jacobiPoly, ring_choose_add_nat_eq, ring_choose_add_nat_eq]
  have h1 := (ascPochhammer_pos (n - k) (a + 1) (by linarith)).ne'
  have h2 := (ascPochhammer_pos k (b - 1 / 2 + 1) (by linarith)).ne'; positivity

private lemma normalizedJacobiNormSq_symm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (j : ℕ) :
    JN α β j = JN β α j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [normalizedJacobiNormSq_zero, hα, hβ]
  · rw [normalizedJacobiNormSq_eq_pochhammer hα hβ j (Or.inl hj0),
      normalizedJacobiNormSq_eq_pochhammer hβ hα j (Or.inl hj0), add_comm α β]; ring

private lemma sum_jacobiPoly_eval_one_sq_div {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    ∑ j ∈ range (N + 1), ((JP α β j).eval 1) ^ 2 / JN α β j =
      poch(N, α + 2) * poch(N, α + β + 2) / ((N ! : ℝ) * poch(N, β + 1)) := by
  induction N with
  | zero => simp [normalizedJacobiNormSq_zero hα hβ]
  | succ m ih =>
    rw [sum_range_succ, ih, eval_one_jacobiPoly, ring_choose_add_nat_eq,
      normalizedJacobiNormSq_eq_pochhammer hα hβ (m + 1) (Or.inl m.succ_ne_zero),
      show poch(m + 1, α + 1) = (α + 1) * poch(m, α + 2) by
        simpa [add_assoc, one_add_one_eq_two] using
          TauCeti.ascPochhammer_succ_eval_left m (α + 1),
      ascPochhammer_succ_eval m (α + 2), ascPochhammer_succ_eval m (α + β + 2),
      ascPochhammer_succ_eval m (β + 1), Nat.factorial_succ]
    have hmf : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast m.factorial_pos
    have := ascPochhammer_pos m (β + 1) (by linarith)
    have := ascPochhammer_pos m (α + β + 2) (by linarith)
    push_cast; field_simp (discharger := first | positivity | linarith); ring

private lemma zonalGegenbauerPoly_eval_one_succ {b : ℝ} (hb : -1 / 2 < b) (k : ℕ) :
    (zonalGegenbauerPoly b (k + 1)).eval 1 =
      poch(k + 1, 2 * b + 1) / ((k + 1)! : ℝ) + poch(k, 2 * b + 1) / (k ! : ℝ) := by
  have hα : -1 < b - 1 / 2 := by linarith
  rw [zonalGegenbauerPoly_eq_jacobi_div hb (k + 1), eval_mul, eval_C, eval_one_jacobiPoly,
    normalizedJacobiNormSq_eq_pochhammer hα hα (k + 1) (Or.inl k.succ_ne_zero),
    ring_choose_add_nat_eq, show b - 1 / 2 + 1 = b + 1 / 2 by ring,
    show (b - 1 / 2) + (b - 1 / 2) + 2 = 2 * b + 1 by ring,
    show (b - 1 / 2) + (b - 1 / 2) + ((k + 1 : ℕ) : ℝ) + 1 = 2 * b + 1 + k by push_cast; ring,
    show (b - 1 / 2) + (b - 1 / 2) + 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * b + 2 * k + 2 by
      push_cast; ring]
  have := ascPochhammer_pos (k + 1) ((b * 2 + 1) / 2) (by linarith)
  have : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast k.factorial_pos
  field_simp (discharger := first | positivity | linarith)
  rw [ascPochhammer_succ_eval k (b * 2 + 1), Nat.factorial_succ]; push_cast; ring

private lemma sum_pochhammer_vandermonde_div_fact (u v : ℝ) (M : ℕ) :
    ∑ k ∈ range (M + 1), (poch(M - k, u) / ((M - k)! : ℝ)) * (poch(k, v) / (k ! : ℝ)) =
      poch(M, u + v) / (M ! : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr M.factorial_ne_zero), sum_mul, add_comm u v,
    ascPochhammer_eval_add_eq_sum v u M]
  refine sum_congr rfl fun k hk ↦ ?_
  have hch : (M ! : ℝ) = (M.choose k : ℝ) * (k ! : ℝ) * ((M - k)! : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (mem_range.mp hk))).symm
  rw [hch]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (M - k).factorial_ne_zero]

private lemma parabolicSumKernel_corner_corner_eq {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (n : ℕ) : parabolicSumKernel a b n parabolicCorner parabolicCorner =
      ((JP (a + b + 1) b n).eval 1) ^ 2 / JN (a + b + 1) b n := by
  have hrew : parabolicSumKernel a b n parabolicCorner parabolicCorner =
      ∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1), (JB (b + k) a / JB b a) *
        (((JP a (b + k) (m - k)).eval 1) ^ 2 / JN a (b + k) (m - k)) *
        (zonalGegenbauerPoly b k).eval 1 := by
    rw [parabolicSumKernel_def]; refine sum_congr rfl fun m _ ↦ ?_
    have hbnd := parabolicReprodKernel_boundary_left a hb m (y := parabolicCorner) zero_le_one
    rw [Real.sqrt_one, ← parabolicCorner_def] at hbnd; rw [hbnd]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [parabolicCorner_fst, parabolicCorner_snd, Real.sqrt_one, div_one, Real.one_rpow,
      mul_one, mul_one, show (1 : ℝ) - 2 * 1 = -1 by ring, show (-1 : ℝ) = -(1 : ℝ) by ring,
      jacobiPoly_eval_neg, mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul, ← sq, normalizedJacobiNormSq_symm (by linarith) ha]
  rw [hrew]; simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
  have hswap : ∀ k ∈ Ico 0 (n + 1), (∑ m ∈ Ico k (n + 1), (JB (b + k) a / JB b a) *
        (((JP a (b + k) (m - k)).eval 1) ^ 2 / JN a (b + k) (m - k)) *
        (zonalGegenbauerPoly b k).eval 1) = (poch(n, a + b + 2) / poch(n, b + 1)) *
        ((poch(n - k, a + 2) / ((n - k)! : ℝ)) * (zonalGegenbauerPoly b k).eval 1) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_Ico.mp hk).2
    have hinner : (∑ m ∈ Ico k (n + 1), (JB (b + k) a / JB b a) *
          (((JP a (b + k) (m - k)).eval 1) ^ 2 / JN a (b + k) (m - k)) *
          (zonalGegenbauerPoly b k).eval 1) = (JB (b + k) a / JB b a) *
          (zonalGegenbauerPoly b k).eval 1 *
          ∑ j ∈ range (n - k + 1), ((JP a (b + k) j).eval 1) ^ 2 / JN a (b + k) j := by
      rw [mul_sum]; simp_rw [range_eq_Ico]
      exact sum_bij' (fun m _ ↦ m - k) (fun j _ ↦ k + j)
        (fun _ hm ↦ by simp only [mem_Ico] at hm ⊢; omega)
        (fun _ hj ↦ by simp only [mem_Ico] at hj ⊢; omega)
        (fun _ hm ↦ by simp only [mem_Ico] at hm; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by ring)
    rw [hinner, sum_jacobiPoly_eval_one_sq_div ha (by linarith) (n - k), ← inv_div,
      jacobiBetaConst_div_add_nat (by linarith) ha k, inv_div]
    have hnk : k + (n - k) = n := Nat.add_sub_of_le hkn
    have hp_ab : poch(k, b + a + 2) * poch(n - k, a + (b + k) + 2) = poch(n, a + b + 2) := by
      rw [add_comm b a, show a + (b + (k : ℝ)) + 2 = a + b + 2 + k by ring,
        ← TauCeti.ascPochhammer_add_eval, hnk]
    have hp_b : poch(k, b + 1) * poch(n - k, b + k + 1) = poch(n, b + 1) := by
      rw [show b + (k : ℝ) + 1 = b + 1 + k by ring, ← TauCeti.ascPochhammer_add_eval, hnk]
    have h1 := (ascPochhammer_pos k (b + 1) (by linarith)).ne'
    have h2 := (ascPochhammer_pos (n - k) (b + k + 1) (by linarith)).ne'
    rw [← hp_ab, ← hp_b]; field_simp [h1, h2, Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]
  rw [sum_congr rfl hswap, ← mul_sum, ← range_eq_Ico]
  have hab1 : -1 < a + b + 1 := by linarith
  have hb1 : -1 < b := by linarith
  rcases n with _ | m
  · simp [normalizedJacobiNormSq_zero hab1 hb1]
  · have hsplit_z : ∑ k ∈ range (m + 2),
        (poch(m + 1 - k, a + 2) / ((m + 1 - k)! : ℝ)) * (zonalGegenbauerPoly b k).eval 1 =
        (∑ k ∈ range (m + 2), (poch(m + 1 - k, a + 2) / ((m + 1 - k)! : ℝ)) *
          (poch(k, 2 * b + 1) / (k ! : ℝ))) +
        ∑ l ∈ range (m + 1), (poch(m - l, a + 2) / ((m - l)! : ℝ)) *
          (poch(l, 2 * b + 1) / (l ! : ℝ)) := by
      rw [sum_range_succ' _ (m + 1), sum_range_succ' _ (m + 1)]
      simp only [Nat.sub_zero, zonalGegenbauerPoly_zero, eval_one, mul_one, ascPochhammer_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, Nat.succ_sub_succ_eq_sub]
      simp_rw [zonalGegenbauerPoly_eval_one_succ hb, mul_add, sum_add_distrib]; ring
    rw [hsplit_z, sum_pochhammer_vandermonde_div_fact (a + 2) (2 * b + 1) (m + 1),
      sum_pochhammer_vandermonde_div_fact (a + 2) (2 * b + 1) m,
      show a + 2 + (2 * b + 1) = a + 2 * b + 3 by ring, eval_one_jacobiPoly,
      ring_choose_add_nat_eq, normalizedJacobiNormSq_eq_pochhammer hab1 hb1 (m + 1)
        (Or.inl m.succ_ne_zero),
      show a + b + 1 + 1 = a + b + 2 by ring, show (a + b + 1) + b + 2 = a + 2 * b + 3 by ring,
      show (a + b + 1) + b + ((m + 1 : ℕ) : ℝ) + 1 = a + 2 * b + 3 + m by push_cast; ring,
      show (a + b + 1) + b + 2 * ((m + 1 : ℕ) : ℝ) + 1 = a + 2 * b + 2 * m + 4 by
        push_cast; ring]
    have : 0 < (m ! : ℝ) := by exact_mod_cast m.factorial_pos
    have := ascPochhammer_pos (m + 1) (b + 1) (by linarith)
    have := ascPochhammer_pos (m + 1) (a + b + 2) (by linarith)
    have := ascPochhammer_pos m (a + 2 * b + 3) (by linarith)
    rw [ascPochhammer_succ_eval m (a + 2 * b + 3), Nat.factorial_succ]
    push_cast; field_simp (discharger := first | positivity | linarith); ring

end CornerArgumentAndEndpoint

section CornerKernelIdentity

private def cornerPhi (r : ℕ) (A B K : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), (m.choose i : ℝ) * poch(i, A + m) * poch(m - i, B) * poch(i, K) *
    poch(m - i, A + B + K + r + m + i)

private lemma cornerPhi_zero {A B K : ℝ} (hB : 0 < B) (hABK : 0 < A + B + K) (m : ℕ) :
    cornerPhi 0 A B K m = poch(m, B + K) * poch(m, A + B + m) := by
  set E := A + B + K + m
  have hE := (ascPochhammer_pos m E (by dsimp only [E]; linarith)).ne'
  have hEAB : poch(m, E - (A + m) - K) ≠ 0 := by
    rw [show E - (A + (m : ℝ)) - K = B by dsimp only [E]; ring]
    exact (ascPochhammer_pos m B hB).ne'
  have hps := terminatingGeneralized_pfaffSaalschutz m (A + m) K E hE hEAB
  rw [show E - (A + (m : ℝ)) - K = B by dsimp only [E]; ring,
    show E - (A + (m : ℝ)) = B + K by dsimp only [E]; ring,
    show E - K = A + B + m by dsimp only [E]; ring,
    show 1 + (A + (m : ℝ)) + K - E - m = 1 - B - m by dsimp only [E]; ring,
    eq_div_iff (mul_ne_zero hE (ascPochhammer_pos m B hB).ne')] at hps
  rw [← hps, terminatingGeneralized_def, sum_mul, cornerPhi, Nat.cast_zero]
  refine sum_congr rfl fun i hi ↦ ?_; have him := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hneg : poch(i, -(m : ℝ)) = (-1 : ℝ) ^ i * (m.choose i : ℝ) * (i ! : ℝ) :=
    (div_eq_iff hif).mp (ascPochhammer_eval_neg_natCast_div_factorial m i)
  have hEsplit : poch(m, E) = poch(i, E) * poch(m - i, A + B + K + 0 + m + i) := by
    rw [show A + B + K + 0 + (m : ℝ) + i = E + i by dsimp only [E]; ring,
      ← TauCeti.ascPochhammer_add_eval, Nat.add_sub_of_le him]
  have hBsplit : poch(m, B) = (-1 : ℝ) ^ i * poch(i, 1 - B - m) * poch(m - i, B) := by
    have h1 := TauCeti.ascPochhammer_eval_neg_sub_add_one (B + ((m - i : ℕ) : ℝ)) i
    rw [show -(B + ((m - i : ℕ) : ℝ)) - i + 1 = 1 - B - m by rw [Nat.cast_sub him]; ring] at h1
    conv_lhs => rw [← Nat.sub_add_cancel him, TauCeti.ascPochhammer_add_eval]
    rw [h1]; linear_combination (poch(m - i, B) * poch(i, B + ((m - i : ℕ) : ℝ))) * hsq.symm
  have hEi := TauCeti.ascPochhammer_eval_ne_zero_of_le him hE
  have hBi : poch(i, 1 - B - m) ≠ 0 := fun h0 ↦
    (ascPochhammer_pos m B hB).ne' (by rw [h0, mul_zero, zero_mul] at hBsplit; exact hBsplit)
  simp only [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [hneg, hEsplit, hBsplit]; field_simp [hif, hEi, hBi]; rw [hsq, mul_one]

private lemma choose_succ_mul_succ_cast (m l : ℕ) :
    ((m + 1).choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.choose l : ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq m l).symm

private lemma cornerPhi_succ (r : ℕ) (A B K : ℝ) (m : ℕ) :
    cornerPhi (r + 1) A B K m = cornerPhi r A B (K + 1) m -
      if m = 0 then 0 else (m : ℝ) * (A + m) * cornerPhi r (A + 2) B (K + 1) (m - 1) := by
  rcases m with _ | m
  · simp [cornerPhi]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eq_sub_iff_add_eq]
    suffices h : cornerPhi r A B (K + 1) (m + 1) - cornerPhi (r + 1) A B K (m + 1) =
        ((m + 1 : ℕ) : ℝ) * (A + ((m + 1 : ℕ) : ℝ)) * cornerPhi r (A + 2) B (K + 1) m by linarith
    rw [cornerPhi, cornerPhi, ← sum_sub_distrib, sum_range_succ' _ (m + 1)]
    have hz : (m + 1 : ℕ).choose 0 * poch(0, A + ((m + 1 : ℕ) : ℝ)) * poch(m + 1 - 0, B) *
        poch(0, K + 1) * poch(m + 1 - 0, A + B + (K + 1) + r + ((m + 1 : ℕ) : ℝ) + (0 : ℕ)) -
        (m + 1 : ℕ).choose 0 * poch(0, A + ((m + 1 : ℕ) : ℝ)) * poch(m + 1 - 0, B) * poch(0, K) *
        poch(m + 1 - 0, A + B + K + ((r + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) + (0 : ℕ)) = 0 := by
      simp only [Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, eval_one, mul_one,
        one_mul, Nat.sub_zero, Nat.cast_zero, add_zero, sub_eq_zero]; congr 2; push_cast; ring
    rw [hz, add_zero, cornerPhi, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
    have hK : poch(l + 1, K + 1) - poch(l + 1, K) = ((l + 1 : ℕ) : ℝ) * poch(l, K + 1) := by
      rw [ascPochhammer_succ_eval l (K + 1), TauCeti.ascPochhammer_succ_eval_left]
      push_cast; ring
    have hA : poch(l + 1, A + ((m + 1 : ℕ) : ℝ)) =
        (A + ((m + 1 : ℕ) : ℝ)) * poch(l, A + 2 + m) := by
      rw [TauCeti.ascPochhammer_succ_eval_left]; congr 2; push_cast; ring
    rw [Nat.succ_sub_succ_eq_sub, hA,
      show A + B + K + ((r + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) =
        A + 2 + B + (K + 1) + r + m + l by push_cast; ring,
      show A + B + (K + 1) + (r : ℝ) + ((m + 1 : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) =
        A + 2 + B + (K + 1) + r + m + l by push_cast; ring]
    linear_combination (A + ((m + 1 : ℕ) : ℝ)) * (poch(l, A + 2 + m) * poch(m - l, B) *
      poch(m - l, A + 2 + B + (K + 1) + r + m + l)) * (((m + 1).choose (l + 1) : ℝ) * hK +
        poch(l, K + 1) * choose_succ_mul_succ_cast m l)

private lemma cornerPhi_eq_sum (r : ℕ) {A B K : ℝ} (hB : 0 < B) (hABK : 0 < A + B + K) (m : ℕ) :
    cornerPhi r A B K m = ∑ t ∈ range (r + 1), (r.choose t : ℝ) * (-1 : ℝ) ^ t *
      (m.descFactorial t : ℝ) * poch(t, A + m) * poch(m - t, B + K + r) *
      poch(m - t, A + B + t + m) := by
  induction r generalizing A K m with
  | zero => simpa [Nat.descFactorial_zero] using cornerPhi_zero hB hABK m
  | succ r ih =>
    rw [cornerPhi_succ, ih (by linarith) m]
    let term (c : ℝ) (t : ℕ) : ℝ := c * (-1 : ℝ) ^ t * (m.descFactorial t : ℝ) *
      poch(t, A + m) * poch(m - t, B + (K + 1) + r) * poch(m - t, A + B + t + m)
    have hsplit : ∑ t ∈ range (r + 2), term ((r + 1).choose t : ℝ) t =
        (∑ t ∈ range (r + 1), term (r.choose t : ℝ) t) +
        ∑ s ∈ range (r + 1), term (r.choose s : ℝ) (s + 1) := by
      rw [sum_range_succ' _ (r + 1)]
      have hterm : ∀ k ∈ range (r + 1), term ((r + 1).choose (k + 1) : ℝ) (k + 1) =
          term (r.choose k : ℝ) (k + 1) + term (r.choose (k + 1) : ℝ) (k + 1) := fun k _ ↦ by
        dsimp only [term]; rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [sum_congr rfl hterm, sum_add_distrib, add_assoc]
      conv_lhs => rhs; lhs; rw [sum_range_succ _ r]
      conv_rhs => lhs; rw [sum_range_succ' _ r]
      simp [term, Nat.choose_succ_self]; ring
    simp_rw [show B + K + ((r + 1 : ℕ) : ℝ) = B + (K + 1) + r by push_cast; ring]
    change _ = ∑ t ∈ range (r + 2), term ((r + 1).choose t : ℝ) t; rw [hsplit]
    rcases m with _ | m'
    · simp [term]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (by linarith) m', mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1; refine sum_congr rfl fun s _ ↦ ?_
      have hdf : ((m' + 1).descFactorial (s + 1) : ℝ) =
          ((m' + 1 : ℕ) : ℝ) * (m'.descFactorial s : ℝ) := by
        rw [Nat.succ_descFactorial_succ]; push_cast; rfl
      have hAp : poch(s + 1, A + ((m' + 1 : ℕ) : ℝ)) =
          (A + ((m' + 1 : ℕ) : ℝ)) * poch(s, A + 2 + m') := by
        rw [TauCeti.ascPochhammer_succ_eval_left]; congr 2; push_cast; ring
      dsimp only [term]; rw [Nat.succ_sub_succ_eq_sub, hdf, hAp, pow_succ,
        show A + B + ((s + 1 : ℕ) : ℝ) + ((m' + 1 : ℕ) : ℝ) = A + 2 + B + s + m' by
          push_cast; ring]; ring

private def cornerHTerm (α β : ℝ) (c : ℝ) (t d1 d2 : ℕ) (g : ℝ) : ℝ[X] :=
  C (c * (-1 : ℝ) ^ t) * descP t * ap(t, X + C α) * ap(d1, X + C β) * ap(d2, X + C g)

private def cornerHPoly (r D : ℕ) (α β γ : ℝ) : ℝ[X] :=
  ∑ t ∈ range (r + 1), cornerHTerm α β (r.choose t : ℝ) t (D - t) (r - t) (γ + t)

private lemma ascPochhammer_comp_add_C_succ (k : ℕ) (c : ℝ) :
    ap(k + 1, X + C c) = ap(k, X + C c) * (X + C (c + k)) := by
  rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ← map_natCast C k,
    C_add]; ring

private lemma ascPochhammer_comp_add_C_shift (k : ℕ) (c : ℝ) :
    ap(k, X + C c) = (ap(k, X + C (c + 1))).comp (X - 1) := by
  rw [comp_assoc]; congr 1; simp only [add_comp, X_comp, C_comp, one_comp, C_add, map_one]; ring

private lemma cornerHPoly_rec (r D : ℕ) (hrD : r ≤ D) (α β γ : ℝ) :
    cornerHPoly (r + 1) (D + 1) α β γ =
      (C (β + D + γ - α) * X + C ((β + D) * γ)) * cornerHPoly r D α β (γ + 1) -
      if r = 0 then 0 else C ((r : ℝ) * (β + D - γ + α)) * X * (X + C α) *
        (cornerHPoly (r - 1) (D - 1) (α + 2) (β + 1) (γ + 3)).comp (X - 1) := by
  have hL : cornerHPoly (r + 1) (D + 1) α β γ =
      ∑ t ∈ range (r + 1), cornerHTerm α β (r.choose t : ℝ) t (D - t) (r - t) (γ + 1 + t) *
        ((X + C (β + D - t)) * (X + C (γ + t)) - (X - C (t : ℝ)) * (X + C (α + t))) := by
    rw [cornerHPoly, sum_range_succ' _ (r + 1)]
    have h1 : ∀ s ∈ range (r + 1),
        cornerHTerm α β ((r + 1).choose (s + 1) : ℝ) (s + 1) (D + 1 - (s + 1)) (r + 1 - (s + 1))
            (γ + ((s + 1 : ℕ) : ℝ)) =
          cornerHTerm α β (r.choose (s + 1) : ℝ) (s + 1) (D - s) (r - s) (γ + 1 + s) +
          cornerHTerm α β (r.choose s : ℝ) (s + 1) (D - s) (r - s) (γ + 1 + s) := fun s _ ↦ by
      simp only [cornerHTerm, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub,
        show γ + ((s + 1 : ℕ) : ℝ) = γ + 1 + s by push_cast; ring]
      push_cast; simp only [C_add, C_mul]; ring
    have hshift : (∑ s ∈ range (r + 1),
          cornerHTerm α β (r.choose (s + 1) : ℝ) (s + 1) (D - s) (r - s) (γ + 1 + s)) +
        cornerHTerm α β ((r + 1).choose 0 : ℝ) 0 (D + 1 - 0) (r + 1 - 0) (γ + ((0 : ℕ) : ℝ)) =
        ∑ t ∈ range (r + 1),
          cornerHTerm α β (r.choose t : ℝ) t (D + 1 - t) (r + 1 - t) (γ + t) := by
      rw [sum_range_succ _ r, show cornerHTerm α β (r.choose (r + 1) : ℝ) (r + 1) (D - r) (r - r)
          (γ + 1 + r) = 0 by simp [cornerHTerm, Nat.choose_succ_self], add_zero,
        sum_range_succ' _ r]
      congr 1
      · refine sum_congr rfl fun s hs ↦ ?_; have hsr : s < r := mem_range.mp hs
        simp only [cornerHTerm, show D + 1 - (s + 1) = D - s by omega,
          show r + 1 - (s + 1) = r - s by omega,
          show γ + ((s + 1 : ℕ) : ℝ) = γ + 1 + s by push_cast; ring]
      · simp [cornerHTerm]
    rw [sum_congr rfl h1, sum_add_distrib, add_right_comm, hshift, ← sum_add_distrib]
    refine sum_congr rfl fun t ht ↦ ?_; have htr : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hD1 : ap(D + 1 - t, X + C β) = ap(D - t, X + C β) * (X + C (β + D - t)) := by
      rw [show D + 1 - t = (D - t) + 1 by omega, ascPochhammer_comp_add_C_succ,
        Nat.cast_sub (htr.trans hrD)]; simp only [C_sub, C_add]; ring
    have hr1 : ap(r + 1 - t, X + C (γ + t)) =
        (X + C (γ + t)) * ap(r - t, X + C (γ + 1 + t)) := by
      rw [show r + 1 - t = (r - t) + 1 by omega, ascPochhammer_succ_left, mul_comp, X_comp,
        comp_assoc, add_comp, X_comp, one_comp, ← map_one C]
      congr 2; simp only [C_add]; ring
    simp only [cornerHTerm, hD1, hr1, descPochhammer_succ_right, map_natCast C,
      ascPochhammer_comp_add_C_succ t α, pow_succ, C_mul, C_neg, map_one]; ring
  have hquad (t : ℕ) : (X + C (β + D - t)) * (X + C (γ + t)) - (X - C (t : ℝ)) * (X + C (α + t)) =
      (C (β + D + γ - α) * X + C ((β + D) * γ)) + C ((t : ℝ) * (β + D - γ + α)) := by
    simp only [C_add, C_sub, C_mul]; ring
  rw [hL, sum_congr rfl fun t _ ↦ by rw [hquad t, mul_add], sum_add_distrib]
  have hfirst : ∑ t ∈ range (r + 1), cornerHTerm α β (r.choose t : ℝ) t (D - t) (r - t)
        (γ + 1 + t) * (C (β + D + γ - α) * X + C ((β + D) * γ)) =
      (C (β + D + γ - α) * X + C ((β + D) * γ)) * cornerHPoly r D α β (γ + 1) := by
    rw [cornerHPoly, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hfirst]; rcases r with _ | r'
  · simp [cornerHTerm]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rcases D with _ | D'
    · omega
    · simp only [Nat.add_sub_cancel]; rw [sum_range_succ' _ (r' + 1)]
      have hz0 : cornerHTerm α β ((r' + 1).choose 0 : ℝ) 0 (D' + 1 - 0) (r' + 1 - 0)
          (γ + 1 + (0 : ℕ)) * C (((0 : ℕ) : ℝ) * (β + ((D' + 1 : ℕ) : ℝ) - γ + α)) = 0 := by simp
      rw [hz0, add_zero]; conv_rhs => rw [sub_eq_add_neg]
      congr 1
      rw [cornerHPoly, Polynomial.sum_comp, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      have ha : ap(u + 1, X + C α) = (X + C α) * (ap(u, X + C (α + 2))).comp (X - 1) := by
        rw [ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc,
          show (X + 1 : ℝ[X]).comp (X + C α) = X + C (α + 1) by simp [C_add]; ring,
          ascPochhammer_comp_add_C_shift u (α + 1)]; ring_nf
      have hb : ap(D' + 1 - (u + 1), X + C β) = (ap(D' - u, X + C (β + 1))).comp (X - 1) := by
        rw [Nat.succ_sub_succ_eq_sub, ascPochhammer_comp_add_C_shift]
      have hg : ap(r' + 1 - (u + 1), X + C (γ + 1 + ((u + 1 : ℕ) : ℝ))) =
          (ap(r' - u, X + C (γ + 3 + u))).comp (X - 1) := by
        rw [Nat.succ_sub_succ_eq_sub, ascPochhammer_comp_add_C_shift _ _,
          show γ + 1 + ((u + 1 : ℕ) : ℝ) + 1 = γ + 3 + u by push_cast; ring]
      simp only [cornerHTerm, mul_comp, C_comp, descPochhammer_succ_left ℝ u,
        ha, hb, hg, pow_succ]
      have hsc := congrArg C (show ((r' + 1).choose (u + 1) : ℝ) * ((-1 : ℝ) ^ u * -1) *
            (((u + 1 : ℕ) : ℝ) * (β + ((D' + 1 : ℕ) : ℝ) - γ + α)) =
          -(((r' + 1 : ℕ) : ℝ) * (β + ((D' + 1 : ℕ) : ℝ) - γ + α) *
            ((r'.choose u : ℝ) * (-1 : ℝ) ^ u)) by
        linear_combination (-((-1 : ℝ) ^ u) * (β + ((D' + 1 : ℕ) : ℝ) - γ + α)) *
          choose_succ_mul_succ_cast r' u)
      simp only [C_neg, C_mul] at hsc ⊢
      linear_combination (X * (X + C α) * (descP u).comp (X - 1) *
        (ap(u, X + C (α + 2))).comp (X - 1) * (ap(D' - u, X + C (β + 1))).comp (X - 1) *
        (ap(r' - u, X + C (γ + 3 + u))).comp (X - 1)) * hsc

private lemma monic_natDegree_ascPochhammer_comp_linear (n : ℕ) {a b : ℝ} (ha : a ≠ 0) :
    (ap(n, C a * X + C b)).leadingCoeff = a ^ n ∧ (ap(n, C a * X + C b)).natDegree = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hdeg : (C a * X + C b + C (k : ℝ)).natDegree = 1 := by
      rw [add_assoc, ← C_add]; compute_degree!
    have hlc : (C a * X + C b + C (k : ℝ)).leadingCoeff = a := by rw [leadingCoeff, hdeg]; simp
    have hstep : ap(k + 1, C a * X + C b) =
        ap(k, C a * X + C b) * (C a * X + C b + C (k : ℝ)) := by
      rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, map_natCast C]
    have hne1 : ap(k, C a * X + C b) ≠ 0 := by
      rw [← leadingCoeff_ne_zero, ih.1]; exact pow_ne_zero k ha
    have hne2 : C a * X + C b + C (k : ℝ) ≠ 0 := by rw [← leadingCoeff_ne_zero, hlc]; exact ha
    rw [hstep]; exact ⟨by rw [leadingCoeff_mul, ih.1, hlc, pow_succ],
      by rw [natDegree_mul hne1 hne2, ih.2, hdeg]⟩

private lemma monic_natDegree_ascPochhammer_add (n : ℕ) (b : ℝ) :
    (ap(n, X + C b)).Monic ∧ (ap(n, X + C b)).natDegree = n := by
  simpa [Monic] using monic_natDegree_ascPochhammer_comp_linear n (b := b) one_ne_zero

private lemma natDegree_cornerHPoly_le (r : ℕ) :
    ∀ {D : ℕ}, r ≤ D → ∀ α β γ : ℝ, (cornerHPoly r D α β γ).natDegree ≤ D := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro D hrD α β γ; rcases r with _ | r1
    · simpa [cornerHPoly, cornerHTerm] using (monic_natDegree_ascPochhammer_add D β).2.le
    · rcases D with _ | D1
      · omega
      · rw [cornerHPoly_rec r1 D1 (by omega) α β γ]
        have ht1 : ((C (β + D1 + γ - α) * X + C ((β + D1) * γ)) *
            cornerHPoly r1 D1 α β (γ + 1)).natDegree ≤ D1 + 1 :=
          natDegree_mul_le.trans (Nat.add_comm 1 D1 ▸ add_le_add (by compute_degree!)
            (ih r1 (Nat.lt_succ_self r1) (by omega) _ _ _))
        rcases r1 with _ | r2
        · simpa using ht1
        · rcases D1 with _ | D2
          · omega
          · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hc : ((cornerHPoly r2 D2 (α + 2) (β + 1) (γ + 3)).comp (X - 1)).natDegree ≤ D2 :=
              natDegree_comp_le.trans ((Nat.mul_le_mul (ih r2 (by omega) (by omega) _ _ _)
                (by compute_degree! : (X - (1 : ℝ[X])).natDegree ≤ 1)).trans (by omega))
            exact (natDegree_sub_le _ _).trans (max_le ht1
              (natDegree_mul_le.trans ((add_le_add (by compute_degree!) hc).trans (by omega))))

private lemma ascPochhammer_comp_dvd_of_le {u v : ℕ} (huv : u ≤ v) (P : ℝ[X]) :
    ap(u, P) ∣ ap(v, P) := by
  refine ⟨(ap(v - u, X + C (u : ℝ))).comp P, ?_⟩
  conv_lhs => rw [← Nat.add_sub_of_le huv, ← ascPochhammer_mul]
  rw [mul_comp, map_natCast C]

private lemma ascPochhammer_comp_two_mul (D : ℕ) (A : ℝ) : ap(D, 2 * X + C (2 * A)) =
    C ((2 : ℝ) ^ D) * ap((D + 1) / 2, X + C A) * ap(D / 2, X + C (A + 1 / 2)) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ← map_natCast C d,
      C_add, ih]
    rcases Nat.even_or_odd' d with ⟨q, rfl | rfl⟩
    · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega,
        show (2 * q) / 2 = q by omega, ascPochhammer_succ_right, mul_comp, add_comp, X_comp,
        natCast_comp, ← map_natCast C q, pow_succ, ← map_ofNat C 2]
      simp only [C_mul, C_add, C_pow, Nat.cast_mul, Nat.cast_ofNat, map_ofNat]; ring
    · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega,
        show (2 * q + 1 + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
      conv_rhs => rhs; rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp,
        ← map_natCast C q]
      rw [pow_succ, ← map_ofNat C 2]
      have h_lin : C 2 * X + C (2 * A) + C ((2 * q + 1 : ℕ) : ℝ) =
          C 2 * (X + (C A + C (1 / 2)) + C (q : ℝ)) := by
        simp only [← C_mul, ← C_add, mul_add]
        have hC : C (2 * A + ((2 * q + 1 : ℕ) : ℝ)) = C (2 * (A + 1 / 2) + 2 * q) := by
          congr 1; push_cast; ring
        rw [add_assoc (C 2 * X), ← C_add, hC]; simp only [C_add, C_mul]; ring
      rw [h_lin]; simp only [C_mul, C_add, C_pow, map_ofNat]; ring

private lemma exists_quot_cornerHPoly {j k : ℕ} (hjk : 1 ≤ j + k) (A B : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ j + k - 1 ∧
      cornerHPoly (j + k - 1) (k + (j + k - 1)) A A (A + B) *
          ap(j + k - 1, X + C (A + 1 / 2)) =
        ap(k + (j + k - 1), 2 * X + C (2 * A)) * Q := by
  set r := j + k - 1; set D := k + r
  have hdvd1 : ap((D + 1) / 2, X + C A) ∣ cornerHPoly r D A A (A + B) := by
    rw [cornerHPoly]; refine Finset.dvd_sum fun t ht ↦ ?_
    have htr : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rcases (by omega : (D + 1) / 2 ≤ t ∨ (D + 1) / 2 ≤ D - t) with h1 | h2
    · exact ((ascPochhammer_comp_dvd_of_le h1 _).mul_left _).mul_right _ |>.mul_right _
    · exact ((ascPochhammer_comp_dvd_of_le h2 _).mul_left _).mul_right _
  obtain ⟨Q1, hQ1⟩ := mul_dvd_mul hdvd1
    (ascPochhammer_comp_dvd_of_le (by omega : D / 2 ≤ r) (X + C (A + 1 / 2)))
  have hNum_eq : cornerHPoly r D A A (A + B) * ap(r, X + C (A + 1 / 2)) =
      ap(D, 2 * X + C (2 * A)) * (C ((2 : ℝ) ^ D)⁻¹ * Q1) := by
    rw [ascPochhammer_comp_two_mul, hQ1]
    have h2 : C ((2 : ℝ) ^ D) * C ((2 : ℝ) ^ D)⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by positivity), map_one]
    linear_combination -(Q1 * ap((D + 1) / 2, X + C A) * ap(D / 2, X + C (A + 1 / 2))) * h2
  refine ⟨C ((2 : ℝ) ^ D)⁻¹ * Q1, ?_, hNum_eq⟩
  have hDen_eq : (2 : ℝ[X]) * X + C (2 * A) = C 2 * X + C (2 * A) := by rw [map_ofNat]
  have hDen_info := monic_natDegree_ascPochhammer_comp_linear D (b := 2 * A) (two_ne_zero' ℝ)
  have hDen_ne : ap(D, 2 * X + C (2 * A)) ≠ 0 := by
    rw [hDen_eq, ← leadingCoeff_ne_zero, hDen_info.1]; positivity
  by_cases hQ0 : C ((2 : ℝ) ^ D)⁻¹ * Q1 = 0
  · simp [hQ0]
  · have hNum_le : (cornerHPoly r D A A (A + B) * ap(r, X + C (A + 1 / 2))).natDegree ≤ D + r :=
      natDegree_mul_le.trans (add_le_add (natDegree_cornerHPoly_le r (by omega) _ _ _)
        (monic_natDegree_ascPochhammer_add r (A + 1 / 2)).2.le)
    rw [hNum_eq, natDegree_mul hDen_ne hQ0, hDen_eq, hDen_info.2] at hNum_le; omega

private lemma poly_eq_sum_ascPochhammer_add (r : ℕ) (A : ℝ) : ∀ P : ℝ[X], P.natDegree ≤ r →
    ∃ c : ℕ → ℝ, P = ∑ d ∈ range (r + 1), C (c d) * ap(d, X + C A) := by
  induction r with
  | zero =>
    intro P hP; refine ⟨fun _ ↦ P.coeff 0, ?_⟩
    rw [Finset.sum_range_one, ascPochhammer_zero, one_comp, mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
  | succ r ih =>
    intro P hP; set B := ap(r + 1, X + C A); have hB := monic_natDegree_ascPochhammer_add (r + 1) A
    set P' := P - C (P.coeff (r + 1)) * B
    have hP'_deg : P'.natDegree ≤ r := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro m hm; simp only [P', coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
      · have hlc : B.coeff (r + 1) = 1 := by rw [← hB.2, ← leadingCoeff]; exact hB.1.leadingCoeff
        rw [hlc, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt (hB.2.le.trans_lt hgt), mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := ih P' hP'_deg
    refine ⟨fun d ↦ if d = r + 1 then P.coeff (r + 1) else c' d, ?_⟩
    rw [sum_range_succ]; simp only [↓reduceIte]
    have hsum : ∑ x ∈ range (r + 1), C (if x = r + 1 then P.coeff (r + 1) else c' x) *
        ap(x, X + C A) = P' := by
      rw [hc']; refine sum_congr rfl fun d hd ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt (mem_range.mp hd))]
    rw [hsum]; dsimp only [P']; ring

private lemma integral_parabolicBiangle_shifted_monomial {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (p q : ℕ) :
    ∫ x in parabolicBiangle, (1 - x.1) ^ p * (1 - x.2) ^ q * parabolicWeight a b x =
      (2 : ℝ) ^ (2 * a + 2 * b + 2 + p + 2 * q) * (JB (b - 1 / 2) (a + q))⁻¹ *
        (JB (a + b + 1 / 2 + p + q) (a + b + 1 / 2 + q))⁻¹ := by
  rw [integral_parabolicBiangle_eq_horiz (integrableOn_mul_parabolicWeight ha hb (by fun_prop))]
  have hslice : ∫ x₁ in (-1 : ℝ)..1,
        ∫ x₂ in x₁ ^ 2..1, (1 - x₁) ^ p * (1 - x₂) ^ q * parabolicWeight a b (x₁, x₂) =
      ∫ x₁ in (-1 : ℝ)..1, (JB (b - 1 / 2) (a + q))⁻¹ *
        JW (a + b + 1 / 2 + p + q) (a + b + 1 / 2 + q) x₁ := by
    refine intervalIntegral.integral_congr_ae ?_; filter_upwards [ae_ne_one] with x₁ hx₁_hi hx₁
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx₁
    have hc_pos : 0 < 1 - x₁ ^ 2 := by nlinarith [hx₁.1, lt_of_le_of_ne hx₁.2 hx₁_hi]
    have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun x₂ ↦ (1 - x₁) ^ p * (1 - x₂) ^ q * parabolicWeight a b (x₁, x₂))
      hc_pos.ne' (x₁ ^ 2)
    simp only [mul_zero, zero_add, mul_one, show (1 - x₁ ^ 2) + x₁ ^ 2 = (1 : ℝ) by ring,
      smul_eq_mul] at hsub
    have heq_int : ∫ u in (0 : ℝ)..1, (1 - x₁) ^ p * (1 - ((1 - x₁ ^ 2) * u + x₁ ^ 2)) ^ q *
          parabolicWeight a b (x₁, (1 - x₁ ^ 2) * u + x₁ ^ 2) =
        (1 - x₁) ^ p * (1 - x₁ ^ 2) ^ (a + b - 1 / 2 + q) *
          ∫ u in (0 : ℝ)..1, u ^ (b - 1 / 2) * (1 - u) ^ (a + q) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_one] with u hu1 hu; rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_lt1 : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)
      rw [parabolicWeight_def, show 1 - ((1 - x₁ ^ 2) * u + x₁ ^ 2) = (1 - x₁ ^ 2) * (1 - u) by
          ring, show (1 - x₁ ^ 2) * u + x₁ ^ 2 - x₁ ^ 2 = (1 - x₁ ^ 2) * u by ring, mul_pow,
        Real.mul_rpow hc_pos.le hu_lt1.le, Real.mul_rpow hc_pos.le hu.1.le,
        ← Real.rpow_natCast (1 - x₁ ^ 2) q, ← Real.rpow_natCast (1 - u) q]
      have h1 : (1 - x₁ ^ 2) ^ (q : ℝ) * ((1 - x₁ ^ 2) ^ a * (1 - x₁ ^ 2) ^ (b - 1 / 2)) =
          (1 - x₁ ^ 2) ^ (a + b - 1 / 2 + q) := by
        rw [← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos]; congr 1; ring
      have h2 : (1 - u) ^ (q : ℝ) * (1 - u) ^ a = (1 - u) ^ (a + q) := by
        rw [← Real.rpow_add hu_lt1]; ring_nf
      linear_combination ((1 - x₁) ^ p * (1 - u) ^ (q : ℝ) * (1 - u) ^ a * u ^ (b - 1 / 2)) * h1
        + ((1 - x₁) ^ p * (1 - x₁ ^ 2) ^ (a + b - 1 / 2 + q) * u ^ (b - 1 / 2)) * h2
    have hval : ∫ x₂ in x₁ ^ 2..1, (1 - x₁) ^ p * (1 - x₂) ^ q * parabolicWeight a b (x₁, x₂) =
        (1 - x₁ ^ 2) * ((1 - x₁) ^ p * (1 - x₁ ^ 2) ^ (a + b - 1 / 2 + q) *
          (JB (b - 1 / 2) (a + q))⁻¹) := by
      rw [← intervalIntegral_rpow_one_sub_rpow (by linarith) (by linarith), ← heq_int, hsub]
      field_simp [hc_pos.ne']
    rw [hval, jacobiWeight_def]
    have h1m : 0 < 1 - x₁ := by linarith [lt_of_le_of_ne hx₁.2 hx₁_hi]
    have h1p : 0 < 1 + x₁ := by linarith [hx₁.1]
    have hc_comb : (1 - x₁ ^ 2) * (1 - x₁ ^ 2) ^ (a + b - 1 / 2 + q) =
        (1 - x₁) ^ (a + b + 1 / 2 + q) * (1 + x₁) ^ (a + b + 1 / 2 + q) := by
      conv_lhs => lhs; rw [← Real.rpow_one (1 - x₁ ^ 2)]
      rw [← Real.rpow_add hc_pos, show 1 + (a + b - 1 / 2 + (q : ℝ)) = a + b + 1 / 2 + q by ring,
        show 1 - x₁ ^ 2 = (1 - x₁) * (1 + x₁) by ring, Real.mul_rpow h1m.le h1p.le]
    have hp_comb : (1 - x₁) ^ p * (1 - x₁) ^ (a + b + 1 / 2 + q) =
        (1 - x₁) ^ (a + b + 1 / 2 + p + q) := by
      rw [← Real.rpow_natCast (1 - x₁) p, ← Real.rpow_add h1m]; ring_nf
    linear_combination (JB (b - 1 / 2) (a + q))⁻¹ *
      ((1 - x₁) ^ p * hc_comb + (1 + x₁) ^ (a + b + 1 / 2 + q) * hp_comb)
  rw [hslice, intervalIntegral.integral_const_mul,
    intervalIntegral_jacobiWeight (by linarith) (by linarith), jacobiWeightNormConst_def,
    mul_inv, ← Real.rpow_neg two_pos.le, neg_neg,
    show (a + b + 1 / 2 + (p : ℝ) + q) + (a + b + 1 / 2 + q) + 1 =
      2 * a + 2 * b + 2 + p + 2 * q by ring]; ring

private lemma intervalIntegrable_rpow_one_sub {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ u * (1 - s) ^ v) volume 0 1 := by
  simpa [add_sub_cancel_right] using
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := u + 1) (b := v + 1)
      (by linarith) (by linarith)

private def cornerCm (α b : ℝ) (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * Ring.choose ((n : ℝ) + α + b + m) m * Ring.choose (α + n) (n - m)

private def cornerTermI (α b : ℝ) (m i : ℕ) : ℝ :=
  (m.choose i : ℝ) * (2 : ℝ) ^ (m - i) * (JB (α + m + i) (b + ((m - i : ℕ) : ℝ)))⁻¹

private lemma jacobi_cornerArg_integral_eq {α b : ℝ} (hα : -1 < α) (hb : -1 < b) (n : ℕ)
    (x : ℝ × ℝ) :
    JWC α b * ∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg x t) * JW α b t =
      JB α b * ∑ m ∈ range (n + 1), cornerCm α b n m *
        ∑ i ∈ range (m + 1), cornerTermI α b m i * ((1 - x.1) ^ (m - i) * (1 - x.2) ^ i) := by
  have hc_arg : Continuous (parabolicCornerArg x) := by
    rw [show parabolicCornerArg x = _ from funext (parabolicCornerArg_def x)]; fun_prop
  rw [← intervalIntegral_comp_one_sub_two_mul_jacobiWeight (g := fun t ↦
      (JP α b n).eval (parabolicCornerArg x t)) hα hb
    ((JP α b n).continuous.comp hc_arg).continuousOn]
  congr 1
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      (JP α b n).eval (parabolicCornerArg x (1 - 2 * s)) * s ^ α * (1 - s) ^ b =
      ∑ m ∈ range (n + 1), cornerCm α b n m * ∑ i ∈ range (m + 1),
        (m.choose i : ℝ) * (2 : ℝ) ^ (m - i) * ((1 - x.1) ^ (m - i) * (1 - x.2) ^ i) *
          (s ^ (α + m + i) * (1 - s) ^ (b + ((m - i : ℕ) : ℝ))) := by
    filter_upwards [ae_ne_one] with s hs1 hs; rw [Set.uIoc_of_le zero_le_one] at hs
    have hs1_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
    rw [jacobiPoly_eq_sum_sub_one ℝ α b n]
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_C, eval_sub, eval_one, eval_X, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [show 2⁻¹ * (parabolicCornerArg x (1 - 2 * s) - 1) =
        (-1 : ℝ) * (s ^ 2 * (1 - x.2) + 2 * s * (1 - s) * (1 - x.1)) by
        rw [parabolicCornerArg_def]; ring,
      mul_pow, ← mul_assoc, add_pow, mul_sum, sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_; have him := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hs_pow : (s ^ 2) ^ i * s ^ (m - i) * s ^ α = s ^ (α + m + i) := by
      rw [← pow_mul, ← pow_add, ← Real.rpow_natCast s (2 * i + (m - i)), ← Real.rpow_add hs.1,
        Nat.cast_add, Nat.cast_mul, Nat.cast_sub him]; ring_nf
    have h1s_pow : (1 - s) ^ (m - i) * (1 - s) ^ b = (1 - s) ^ (b + ((m - i : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (1 - s) (m - i), ← Real.rpow_add hs1_pos]; ring_nf
    rw [← hs_pow, ← h1s_pow]; simp only [mul_pow, cornerCm]; ring
  have hint_inner (m i : ℕ) : IntervalIntegrable (fun s : ℝ ↦
      (m.choose i : ℝ) * (2 : ℝ) ^ (m - i) * ((1 - x.1) ^ (m - i) * (1 - x.2) ^ i) *
      (s ^ (α + m + i) * (1 - s) ^ (b + ((m - i : ℕ) : ℝ)))) volume 0 1 :=
    IntervalIntegrable.const_mul (intervalIntegrable_rpow_one_sub
      (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) i])
      (by linarith [Nat.cast_nonneg (α := ℝ) (m - i)])) _
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_finsetSum fun m _ ↦ (intervalIntegrable_iff.mpr
      (integrable_finsetSum _ fun i _ ↦ intervalIntegrable_iff.mp (hint_inner m i))).const_mul _]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint_inner m i]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_rpow_one_sub_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) i])
    (by linarith [Nat.cast_nonneg (α := ℝ) (m - i)]), cornerTermI]; ring

private def cornerG0 (a b : ℝ) (j k : ℕ) : ℝ :=
  let r := j + k - 1; let D := k + r; let A := a + b + 2; let B := b + 1
  parabolicNormConst a b * (2 : ℝ) ^ (2 * a + 2 * b + 2 + j + 2 * k) *
    (Γ (b + 1 / 2) * Γ (a + 1 + k) * Γ (A + 1 / 2 + r) * Γ A * Γ B / (Γ (2 * A + D) * Γ (A + B)))

private def cornerMomentConst (a b : ℝ) (j k : ℕ) : ℝ :=
  let r := j + k - 1; let D := k + r; let A := a + b + 2; let B := b + 1
  cornerG0 a b j k * (poch(D, 2 * A) / (poch(r, A + 1 / 2) * poch(D, A) * poch(r, A + B)))

private lemma corner_moment_lhs_term {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {j k : ℕ} (hjk1 : 1 ≤ j + k) (m i : ℕ) (him : i ≤ m) :
    parabolicNormConst a b * ∫ x in parabolicBiangle, cornerTermI (a + b + 1) b m i *
        ((1 - x.1) ^ (j + (m - i)) * (1 - x.2) ^ (k + i)) * parabolicWeight a b x =
      cornerG0 a b j k * (((4 : ℝ) ^ m * poch(m, a + b + 2 + 1 / 2 + ((j + k - 1 : ℕ) : ℝ)) *
          poch(m, a + b + 2) / (poch(2 * m, 2 * (a + b + 2) + ((k + (j + k - 1) : ℕ) : ℝ)) *
            poch(2 * m, a + b + 2 + (b + 1)))) * ((m.choose i : ℝ) * poch(i, a + b + 2 + m) *
          poch(m - i, b + 1) * poch(i, a + 1 + k) * poch(m - i,
            a + b + 2 + (b + 1) + (a + 1 + k) + ((j + k - 1 : ℕ) : ℝ) + m + i))) := by
  set α := a + b + 1; set r := j + k - 1; set D := k + r
  set A := a + b + 2; set B := b + 1; set K := a + 1 + k
  have hA : 0 < A := by dsimp only [A]; linarith
  have hB : 0 < B := by dsimp only [B]; linarith
  have hK : 0 < K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have heq : ∫ x in parabolicBiangle, cornerTermI α b m i *
        ((1 - x.1) ^ (j + (m - i)) * (1 - x.2) ^ (k + i)) * parabolicWeight a b x =
      cornerTermI α b m i * ∫ x in parabolicBiangle,
        (1 - x.1) ^ (j + (m - i)) * (1 - x.2) ^ (k + i) * parabolicWeight a b x := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [heq, integral_parabolicBiangle_shifted_monomial ha hb (j + (m - i)) (k + i), cornerTermI]
  have hpow2 : (2 : ℝ) ^ (m - i) *
      (2 : ℝ) ^ (2 * a + 2 * b + 2 + ((j + (m - i) : ℕ) : ℝ) + 2 * ((k + i : ℕ) : ℝ)) =
      (2 : ℝ) ^ (2 * a + 2 * b + 2 + j + 2 * k) * (4 : ℝ) ^ m := by
    rw [← Real.rpow_natCast 2 (m - i), ← Real.rpow_add two_pos,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul,
      ← Real.rpow_natCast 2 (2 * m), ← Real.rpow_add two_pos]
    congr 1; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub him, Nat.cast_mul]; ring
  have hij : ((j + (m - i) : ℕ) : ℝ) + ((k + i : ℕ) : ℝ) = r + 1 + m := by
    exact_mod_cast (by omega : j + (m - i) + (k + i) = r + 1 + m)
  have hg1 : Γ (α + m + i + 1) = poch(m, A) * poch(i, A + m) * Γ A := by
    rw [show α + (m : ℝ) + i + 1 = A + ((m + i : ℕ) : ℝ) by dsimp only [α, A]; push_cast; ring,
      gamma_add_nat hA (m + i), TauCeti.ascPochhammer_add_eval]
  have hg2 : Γ (b + ((m - i : ℕ) : ℝ) + 1) = poch(m - i, B) * Γ B := by
    rw [show b + ((m - i : ℕ) : ℝ) + 1 = B + ((m - i : ℕ) : ℝ) by dsimp only [B]; ring]
    exact gamma_add_nat hB (m - i)
  have hg3 : Γ ((α + m + i) + (b + ((m - i : ℕ) : ℝ)) + 2) = poch(2 * m, A + B) * Γ (A + B) := by
    rw [show (α + (m : ℝ) + i) + (b + ((m - i : ℕ) : ℝ)) + 2 = (A + B) + ((2 * m : ℕ) : ℝ) by
      dsimp only [α, A, B]; rw [Nat.cast_sub him]; push_cast; ring]
    exact gamma_add_nat (by positivity) (2 * m)
  have hg4 : Γ (a + ((k + i : ℕ) : ℝ) + 1) = poch(i, K) * Γ K := by
    rw [show a + ((k + i : ℕ) : ℝ) + 1 = K + i by dsimp only [K]; push_cast; ring]
    exact gamma_add_nat hK i
  have hg5 : Γ ((b - 1 / 2) + (a + ((k + i : ℕ) : ℝ)) + 2) =
      Γ (a + b + 1 / 2 + ((k + i : ℕ) : ℝ) + 1) := by congr 1; ring
  have hg6 : Γ ((a + b + 1 / 2 + ((j + (m - i) : ℕ) : ℝ) + ((k + i : ℕ) : ℝ)) + 1) =
      poch(m, A + 1 / 2 + r) * Γ (A + 1 / 2 + r) := by
    rw [add_assoc (a + b + 1 / 2), hij, show a + b + 1 / 2 + ((r : ℝ) + 1 + m) + 1 =
      (A + 1 / 2 + r) + m by dsimp only [A]; ring]
    exact gamma_add_nat (by dsimp only [A]; positivity) m
  have hg7 : Γ ((a + b + 1 / 2 + ((j + (m - i) : ℕ) : ℝ) + ((k + i : ℕ) : ℝ)) +
        (a + b + 1 / 2 + ((k + i : ℕ) : ℝ)) + 2) * poch(m - i, A + B + K + r + m + i) =
      poch(2 * m, 2 * A + D) * Γ (2 * A + D) := by
    rw [add_assoc (a + b + 1 / 2), hij, show a + b + 1 / 2 + ((r : ℝ) + 1 + m) +
        (a + b + 1 / 2 + ((k + i : ℕ) : ℝ)) + 2 = (2 * A + D) + ((m + i : ℕ) : ℝ) by
        dsimp only [A, D]; push_cast; ring, gamma_add_nat (by positivity) (m + i),
      show A + B + K + r = 2 * A + D by dsimp only [A, B, K, D]; push_cast; ring]
    conv_rhs => lhs; rw [show 2 * m = (m + i) + (m - i) by omega, TauCeti.ascPochhammer_add_eval]
    rw [show (2 * A + (D : ℝ)) + ((m + i : ℕ) : ℝ) = 2 * A + D + m + i by push_cast; ring]; ring
  rw [show parabolicNormConst a b * ((m.choose i : ℝ) * (2 : ℝ) ^ (m - i) *
      (JB (α + m + i) (b + ((m - i : ℕ) : ℝ)))⁻¹ *
      ((2 : ℝ) ^ (2 * a + 2 * b + 2 + ((j + (m - i) : ℕ) : ℝ) + 2 * ((k + i : ℕ) : ℝ)) *
        (JB (b - 1 / 2) (a + ((k + i : ℕ) : ℝ)))⁻¹ *
        (JB (a + b + 1 / 2 + ((j + (m - i) : ℕ) : ℝ) + ((k + i : ℕ) : ℝ))
          (a + b + 1 / 2 + ((k + i : ℕ) : ℝ)))⁻¹)) =
      parabolicNormConst a b * (m.choose i : ℝ) * ((2 : ℝ) ^ (m - i) *
        (2 : ℝ) ^ (2 * a + 2 * b + 2 + ((j + (m - i) : ℕ) : ℝ) + 2 * ((k + i : ℕ) : ℝ))) *
        (JB (α + m + i) (b + ((m - i : ℕ) : ℝ)))⁻¹ * (JB (b - 1 / 2) (a + ((k + i : ℕ) : ℝ)))⁻¹ *
        (JB (a + b + 1 / 2 + ((j + (m - i) : ℕ) : ℝ) + ((k + i : ℕ) : ℝ))
          (a + b + 1 / 2 + ((k + i : ℕ) : ℝ)))⁻¹ by ring,
    hpow2, jacobiBetaConst_def, jacobiBetaConst_def, jacobiBetaConst_def,
    inv_div, inv_div, inv_div, show b - 1 / 2 + 1 = b + 1 / 2 by ring, hg1, hg2, hg3, hg4, hg5, hg6,
    cornerG0]
  have hΓ_c : 0 < Γ (a + b + 1 / 2 + ((k + i : ℕ) : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k + i)])
  have hΓ_2AD : 0 < Γ (2 * A + D) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ_AB : 0 < Γ (A + B) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ_mi : 0 < Γ ((a + b + 1 / 2 + ((j + (m - i) : ℕ) : ℝ) + ((k + i : ℕ) : ℝ)) +
      (a + b + 1 / 2 + ((k + i : ℕ) : ℝ)) + 2) := Real.Gamma_pos_of_pos <| by
    linarith [Nat.cast_nonneg (α := ℝ) (j + (m - i)), Nat.cast_nonneg (α := ℝ) (k + i)]
  have hp_2AD := ascPochhammer_pos (2 * m) (2 * A + D) (by positivity)
  have hp_AB := ascPochhammer_pos (2 * m) (A + B) (by positivity)
  dsimp only [r, D, A, B, K] at hg7 hΓ_2AD hΓ_AB hp_2AD hp_AB ⊢
  simp only [mul_div_assoc', div_mul_eq_mul_div, div_div]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (parabolicNormConst a b * (2 : ℝ) ^ (2 * a + 2 * b + 2 + j + 2 * k) *
    (4 : ℝ) ^ m * Γ (b + 1 / 2) * Γ (a + 1 + k) * Γ (a + b + 2 + 1 / 2 + ((j + k - 1 : ℕ) : ℝ)) *
    Γ (a + b + 2) * Γ (b + 1) * Γ (a + b + 2 + (b + 1)) * poch(2 * m, a + b + 2 + (b + 1)) *
    Γ (a + b + 1 / 2 + ((k + i : ℕ) : ℝ) + 1) * (m.choose i : ℝ) * poch(m, a + b + 2) *
    poch(i, a + b + 2 + m) * poch(m - i, b + 1) * poch(i, a + 1 + k) *
    poch(m, a + b + 2 + 1 / 2 + ((j + k - 1 : ℕ) : ℝ))) * hg7.symm

private lemma corner_moment_term_eq {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {j k : ℕ} (hjk1 : 1 ≤ j + k) (Quot : ℝ[X])
    (hQuot_eq : cornerHPoly (j + k - 1) (k + (j + k - 1)) (a + b + 2) (a + b + 2)
        (a + b + 2 + (b + 1)) * ap(j + k - 1, X + C (a + b + 2 + 1 / 2)) =
      ap(k + (j + k - 1), 2 * X + C (2 * (a + b + 2))) * Quot) (m : ℕ) :
    ∫ x, (∑ i ∈ range (m + 1), cornerTermI (a + b + 1) b m i *
        ((1 - x.1) ^ (j + (m - i)) * (1 - x.2) ^ (k + i))) ∂(parabolicMeasure a b) =
      cornerMomentConst a b j k * (Quot.eval (m : ℝ) * (poch(m, a + b + 2) /
        poch(m, a + b + 2 + (b + 1) + ((j + k - 1 : ℕ) : ℝ)))) := by
  set r := j + k - 1; set D := k + r; set A := a + b + 2; set B := b + 1; set K := a + 1 + k
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hK_pos : 0 < K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [integral_parabolicMeasure_eq ha hb]; simp_rw [sum_mul]
  rw [MeasureTheory.integral_finsetSum (range (m + 1))
      fun i _ ↦ integrableOn_mul_parabolicWeight ha hb (by fun_prop), mul_sum,
    sum_congr rfl (fun i hi ↦
      corner_moment_lhs_term ha hb hjk1 m i (Nat.lt_succ_iff.mp (mem_range.mp hi))),
    ← mul_sum, ← mul_sum, ← cornerPhi, cornerPhi_eq_sum r hB_pos (by positivity) m,
    show B + K + r = A + D by dsimp only [A, B, K, D]; push_cast; ring]
  have hH_eval : poch(D, A) * poch(r, A + B) * poch(m, A + B + r) *
      (∑ t ∈ range (r + 1), (r.choose t : ℝ) * (-1 : ℝ) ^ t * (m.descFactorial t : ℝ) *
        poch(t, A + m) * poch(m - t, A + D) * poch(m - t, A + B + t + m)) =
      poch(2 * m, A + B) * poch(m, A) * (cornerHPoly r D A A (A + B)).eval (m : ℝ) := by
    rw [cornerHPoly, eval_finsetSum, mul_sum, mul_sum]; refine sum_congr rfl fun t ht ↦ ?_
    have htr : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
    simp only [cornerHTerm, eval_mul, eval_C, eval_comp, eval_add, eval_X,
      descPochhammer_eval_eq_descFactorial]
    rcases lt_or_ge m t with hlt | hle
    · simp [Nat.descFactorial_of_lt hlt]
    · have hp1 : poch(D, A) * poch(m - t, A + D) = poch(m, A) * poch(D - t, A + m) := by
        rw [← TauCeti.ascPochhammer_add_eval A D (m - t),
          ← TauCeti.ascPochhammer_add_eval A m (D - t),
          show D + (m - t) = m + (D - t) by omega]
      have hp2 : poch(r, A + B) * poch(m, A + B + r) * poch(m - t, A + B + t + m) =
          poch(2 * m, A + B) * poch(r - t, m + (A + B + t)) := by
        rw [← TauCeti.ascPochhammer_add_eval (A + B) r m, show r + m = (m + t) + (r - t) by omega,
          TauCeti.ascPochhammer_add_eval, mul_right_comm _ _ (poch(m - t, _)),
          show A + B + (t : ℝ) + m = A + B + ((m + t : ℕ) : ℝ) by push_cast; ring,
          ← TauCeti.ascPochhammer_add_eval (A + B) (m + t) (m - t),
          show (m + t) + (m - t) = 2 * m by omega]
        congr 2; push_cast; ring
      rw [show (m : ℝ) + A = A + m by ring]
      linear_combination (poch(r, A + B) * poch(m, A + B + r) * poch(m - t, A + B + t + m) *
          ((r.choose t : ℝ) * (-1 : ℝ) ^ t * (m.descFactorial t : ℝ) * poch(t, A + m))) * hp1 +
        (poch(m, A) * poch(D - t, A + m) * ((r.choose t : ℝ) * (-1 : ℝ) ^ t *
          (m.descFactorial t : ℝ) * poch(t, A + m))) * hp2
  have hhalf : poch(r, A + 1 / 2) * poch(m, A + 1 / 2 + r) =
      poch(m, A + 1 / 2) * (ap(r, X + C (A + 1 / 2))).eval (m : ℝ) := by
    rw [← TauCeti.ascPochhammer_add_eval (A + 1 / 2) r m, Nat.add_comm r m,
      TauCeti.ascPochhammer_add_eval (A + 1 / 2) m r, eval_comp, eval_add, eval_X, eval_C,
      add_comm (m : ℝ)]
  have h2AD : poch(D, 2 * A) * poch(2 * m, 2 * A + D) =
      (4 : ℝ) ^ m * poch(m, A) * poch(m, A + 1 / 2) *
        (ap(D, 2 * X + C (2 * A))).eval (m : ℝ) := by
    rw [← TauCeti.ascPochhammer_add_eval (2 * A) D (2 * m), Nat.add_comm D (2 * m),
      TauCeti.ascPochhammer_add_eval (2 * A) (2 * m) D, TauCeti.ascPochhammer_eval_two_mul A m,
      eval_comp]
    simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat]
    congr 2; ring
  have hQ_eval := congrArg (Polynomial.eval (m : ℝ)) hQuot_eq; simp only [eval_mul] at hQ_eval
  have hp1 := (ascPochhammer_pos (2 * m) (2 * A + D) (by positivity)).ne'
  have hp2 := (ascPochhammer_pos (2 * m) (A + B) (by positivity)).ne'
  have hp3 := (ascPochhammer_pos r (A + 1 / 2) (by positivity)).ne'
  have hp4 := (ascPochhammer_pos D A hA_pos).ne'
  have hp5 := (ascPochhammer_pos r (A + B) (by positivity)).ne'
  have hp6 := (ascPochhammer_pos m (A + B + r) (by positivity)).ne'
  rw [cornerMomentConst, mul_assoc (cornerG0 a b j k)]; congr 1
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hp1 hp2)]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hp3 hp4) hp5) hp6) ?_
  set S_m := ∑ t ∈ range (r + 1), (r.choose t : ℝ) * (-1 : ℝ) ^ t * (m.descFactorial t : ℝ) *
    poch(t, A + m) * poch(m - t, A + D) * poch(m - t, A + B + t + m)
  calc _ = (4 : ℝ) ^ m * poch(m, A) * (poch(r, A + 1 / 2) * poch(m, A + 1 / 2 + r)) *
          (poch(D, A) * poch(r, A + B) * poch(m, A + B + r) * S_m) := by ring
    _ = (4 : ℝ) ^ m * poch(m, A) * poch(m, A) * poch(m, A + 1 / 2) * poch(2 * m, A + B) *
          ((ap(D, 2 * X + C (2 * A))).eval (m : ℝ) * Quot.eval (m : ℝ)) := by
        rw [hhalf, hH_eval, ← hQ_eval]; ring
    _ = poch(D, 2 * A) * poch(2 * m, 2 * A + D) * Quot.eval (m : ℝ) *
          poch(m, A) * poch(2 * m, A + B) := by
        linear_combination -(Quot.eval (m : ℝ) * poch(m, A) * poch(2 * m, A + B)) * h2AD
    _ = _ := by
        set x1 := poch(r, A + 1 / 2); have hx1 : x1 ≠ 0 := hp3
        dsimp only [r, D, A, B] at hx1 hp4 hp5 hp6 ⊢; field_simp [hx1, hp4, hp5, hp6]

private lemma corner_jacobi_orthogonality {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {j k n : ℕ} (hjk1 : 1 ≤ j + k) (hjkn : j + k ≤ n) :
    ∫ x, (1 - x.1) ^ j * (1 - x.2) ^ k *
        (∫ t in (-1 : ℝ)..1, (JP (a + b + 1) b n).eval (parabolicCornerArg x t) *
          JW (a + b + 1) b t) ∂(parabolicMeasure a b) = 0 := by
  set α := a + b + 1; have hα : -1 < α := by dsimp only [α]; linarith
  have hb' : -1 < b := by linarith
  suffices hscaled : JWC α b * ∫ x, (1 - x.1) ^ j * (1 - x.2) ^ k *
        (∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg x t) * JW α b t)
        ∂(parabolicMeasure a b) = 0 from
    (mul_eq_zero.mp hscaled).resolve_left (jacobiWeightNormConst_pos hα hb').ne'
  rw [← MeasureTheory.integral_const_mul]
  let term_i (m i : ℕ) (x : ℝ × ℝ) : ℝ :=
    cornerTermI α b m i * ((1 - x.1) ^ (j + (m - i)) * (1 - x.2) ^ (k + i))
  have heq_fn : (fun x : ℝ × ℝ ↦ JWC α b * ((1 - x.1) ^ j * (1 - x.2) ^ k *
        ∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg x t) * JW α b t)) =
      fun x : ℝ × ℝ ↦ JB α b * ∑ m ∈ range (n + 1),
        cornerCm α b n m * ∑ i ∈ range (m + 1), term_i m i x := by
    ext x; have hx := congrArg (fun v ↦ (1 - x.1) ^ j * (1 - x.2) ^ k * v)
      (jacobi_cornerArg_integral_eq hα hb' n x)
    calc _ = (1 - x.1) ^ j * (1 - x.2) ^ k * (JWC α b *
            ∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg x t) * JW α b t) := by ring
      _ = _ := by
          rw [hx, ← mul_assoc, mul_comm ((1 - x.1) ^ j * (1 - x.2) ^ k), mul_assoc, mul_sum]
          congr 1; refine sum_congr rfl fun m _ ↦ ?_
          rw [← mul_assoc, mul_comm ((1 - x.1) ^ j * (1 - x.2) ^ k), mul_assoc, mul_sum]
          congr 1; refine sum_congr rfl fun i _ ↦ ?_
          dsimp only [term_i, cornerTermI]; rw [pow_add, pow_add]; ring
  rw [heq_fn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun m _ ↦
    (integrable_finsetSum _ fun i _ ↦
      integrable_parabolicMeasure_of_continuousOn ha hb (by fun_prop)).const_mul _]
  suffices hsum0 : ∑ m ∈ range (n + 1),
      ∫ x, cornerCm α b n m * ∑ i ∈ range (m + 1), term_i m i x ∂(parabolicMeasure a b) = 0 by
    rw [hsum0, mul_zero]
  set r := j + k - 1; set A := a + b + 2; set B := b + 1
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  obtain ⟨Quot, hQuot_deg, hQuot_eq⟩ := exists_quot_cornerHPoly hjk1 A B
  obtain ⟨cq, hcq⟩ := poly_eq_sum_ascPochhammer_add r A Quot hQuot_deg
  have hterm := corner_moment_term_eq ha hb hjk1 Quot hQuot_eq
  have hterm_full : ∀ m ∈ range (n + 1),
      ∫ x, cornerCm α b n m * ∑ i ∈ range (m + 1), term_i m i x ∂(parabolicMeasure a b) =
      cornerMomentConst a b j k * (Γ (A + B + r) / Γ A) * (cornerCm α b n m *
        ∑ d ∈ range (r + 1), (cq d / Γ (B + ((r - d : ℕ) : ℝ))) *
          ∫ w in (0 : ℝ)..1, w ^ (d + m) * (1 - w) ^ (r - d) * (w ^ α * (1 - w) ^ b)) := by
    intro m _; rw [MeasureTheory.integral_const_mul, hterm m, hcq, eval_finsetSum]
    have hd_beta : ∀ d ∈ range (r + 1),
        (C (cq d) * ap(d, X + C A)).eval (m : ℝ) * (poch(m, A) / poch(m, A + B + r)) =
        (Γ (A + B + r) / Γ A) * ((cq d / Γ (B + ((r - d : ℕ) : ℝ))) *
          ∫ w in (0 : ℝ)..1, w ^ (d + m) * (1 - w) ^ (r - d) * (w ^ α * (1 - w) ^ b)) := by
      intro d hd; have hdr := Nat.lt_succ_iff.mp (mem_range.mp hd)
      have hw_int : ∫ w in (0 : ℝ)..1, w ^ (d + m) * (1 - w) ^ (r - d) * (w ^ α * (1 - w) ^ b) =
          (JB (α + ((d + m : ℕ) : ℝ)) (b + ((r - d : ℕ) : ℝ)))⁻¹ := by
        rw [← intervalIntegral_rpow_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (d + m)])
          (by linarith [Nat.cast_nonneg (α := ℝ) (r - d)])]
        refine intervalIntegral.integral_congr_ae (ae_ne_one.mono fun w hw1 hw ↦ ?_)
        rw [Set.uIoc_of_le zero_le_one] at hw
        have hw1_pos : 0 < 1 - w := sub_pos.mpr (lt_of_le_of_ne hw.2 hw1)
        rw [← Real.rpow_natCast w (d + m), ← Real.rpow_natCast (1 - w) (r - d), mul_mul_mul_comm,
          ← Real.rpow_add hw.1, ← Real.rpow_add hw1_pos,
          add_comm ((d + m : ℕ) : ℝ) α, add_comm ((r - d : ℕ) : ℝ) b]
      rw [hw_int, jacobiBetaConst_def, inv_div]
      simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]
      have hgA : Γ (α + ((d + m : ℕ) : ℝ) + 1) = poch(d, (m : ℝ) + A) * poch(m, A) * Γ A := by
        rw [show α + ((d + m : ℕ) : ℝ) + 1 = A + ((m + d : ℕ) : ℝ) by
            dsimp only [α, A]; push_cast; ring,
          gamma_add_nat hA_pos (m + d), TauCeti.ascPochhammer_add_eval]; ring_nf
      have hgB : Γ (b + ((r - d : ℕ) : ℝ) + 1) = Γ (B + ((r - d : ℕ) : ℝ)) := by
        congr 1; dsimp only [B]; ring
      have hgAB : Γ ((α + ((d + m : ℕ) : ℝ)) + (b + ((r - d : ℕ) : ℝ)) + 2) =
          poch(m, A + B + r) * Γ (A + B + r) := by
        rw [show (α + ((d + m : ℕ) : ℝ)) + (b + ((r - d : ℕ) : ℝ)) + 2 = (A + B + r) + m by
          dsimp only [α, A, B]; rw [Nat.cast_add, Nat.cast_sub hdr]; ring]
        exact gamma_add_nat (by positivity) m
      rw [hgA, hgB, hgAB]
      have hΓA := (Real.Gamma_pos_of_pos hA_pos).ne'
      have hΓB := (Real.Gamma_pos_of_pos (by positivity : 0 < B + ((r - d : ℕ) : ℝ))).ne'
      have hpAB := (ascPochhammer_pos m (A + B + r) (by positivity)).ne'
      have hΓAB := (Real.Gamma_pos_of_pos (by positivity : 0 < A + B + r)).ne'
      field_simp [hΓA, hΓB, hpAB, hΓAB]
    rw [sum_mul, sum_congr rfl hd_beta, ← mul_sum]; dsimp only [A, B, r]; ring
  rw [sum_congr rfl hterm_full, ← mul_sum]
  suffices hvanish : ∑ m ∈ range (n + 1), cornerCm α b n m *
      ∑ d ∈ range (r + 1), (cq d / Γ (B + ((r - d : ℕ) : ℝ))) *
        ∫ w in (0 : ℝ)..1, w ^ (d + m) * (1 - w) ^ (r - d) * (w ^ α * (1 - w) ^ b) = 0 by
    rw [hvanish, mul_zero]
  set R_poly : ℝ[X] := ∑ d ∈ range (r + 1),
    C (cq d / Γ (B + ((r - d : ℕ) : ℝ))) * (C 2⁻¹ * (1 - X)) ^ d * (C 2⁻¹ * (1 + X)) ^ (r - d)
  have hR_deg : R_poly.natDegree < n := by
    have hr_lt : r < n := by dsimp only [r]; omega
    refine (natDegree_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sup_le fun d hd ↦ ?_) hr_lt)
    have hdr := Nat.lt_succ_iff.mp (mem_range.mp hd)
    have h1 : (C (2⁻¹ : ℝ) * (1 - X)).natDegree ≤ 1 := by compute_degree!
    have h2 : (C (2⁻¹ : ℝ) * (1 + X)).natDegree ≤ 1 := by compute_degree!
    exact (natDegree_mul_le.trans (add_le_add
      ((natDegree_C_mul_le _ _).trans
        (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left d h1)))
      (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (r - d) h2)))).trans (by omega)
  have hR_orth0 : ∫ w in (0 : ℝ)..1,
      R_poly.eval (1 - 2 * w) * (JP α b n).eval (1 - 2 * w) * w ^ α * (1 - w) ^ b = 0 := by
    have h0 : JB α b * ∫ w in (0 : ℝ)..1,
        R_poly.eval (1 - 2 * w) * (JP α b n).eval (1 - 2 * w) * w ^ α * (1 - w) ^ b = 0 := by
      rw [intervalIntegral_comp_one_sub_two_mul_jacobiWeight hα hb'
        (g := fun u ↦ R_poly.eval u * (JP α b n).eval u)
        ((R_poly.continuous.mul (JP α b n).continuous).continuousOn),
        show ∫ u in (-1 : ℝ)..1, R_poly.eval u * (JP α b n).eval u * JW α b u =
          ∫ u in (-1 : ℝ)..1, (1 - u) ^ α * (1 + u) ^ b * R_poly.eval u * (JP α b n).eval u from
          intervalIntegral.integral_congr fun _ _ ↦ by rw [jacobiWeight_def]; ring,
        integral_jacobiWeight_mul_poly_eq_zero (Q := R_poly) hα hb' n
          (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hR_deg)), mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left (jacobiBetaConst_pos hα hb').ne'
  have hJ_sum (w : ℝ) : R_poly.eval (1 - 2 * w) * (JP α b n).eval (1 - 2 * w) * w ^ α *
      (1 - w) ^ b = ∑ m ∈ range (n + 1), cornerCm α b n m *
      ∑ d ∈ range (r + 1), (cq d / Γ (B + ((r - d : ℕ) : ℝ))) *
        (w ^ (d + m) * (1 - w) ^ (r - d) * (w ^ α * (1 - w) ^ b)) := by
    rw [jacobiPoly_eq_sum_sub_one ℝ α b n]
    simp only [R_poly, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_sub, eval_add, eval_one,
      eval_X, show (2 : ℝ)⁻¹ * (1 - (1 - 2 * w)) = w by ring,
      show (2 : ℝ)⁻¹ * (1 + (1 - 2 * w)) = 1 - w by ring,
      show (2 : ℝ)⁻¹ * (1 - 2 * w - 1) = (-1 : ℝ) * w by ring]
    rw [mul_sum, sum_mul, sum_mul]; refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, sum_mul, sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_; dsimp only [cornerCm]; rw [pow_add]; ring
  have hint_wd (d m : ℕ) : IntervalIntegrable
      (fun w : ℝ ↦ w ^ (d + m) * (1 - w) ^ (r - d) * (w ^ α * (1 - w) ^ b)) volume 0 1 :=
    ((intervalIntegrable_rpow_one_sub hα hb').mul_continuousOn
      (g := fun w : ℝ ↦ w ^ (d + m) * (1 - w) ^ (r - d)) (by fun_prop)).congr fun _ _ ↦ by ring
  conv_rhs => rw [← hR_orth0]
  simp_rw [hJ_sum]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ (intervalIntegrable_iff.mpr
    (integrable_finsetSum _ fun d _ ↦
      intervalIntegrable_iff.mp ((hint_wd d m).const_mul _))).const_mul _]
  refine sum_congr rfl fun m _ ↦ ?_; rw [intervalIntegral.integral_const_mul]; congr 1
  rw [intervalIntegral.integral_finsetSum fun d _ ↦ (hint_wd d m).const_mul _]
  exact (sum_congr rfl fun d _ ↦ intervalIntegral.integral_const_mul _ _).symm

private lemma continuous_cornerJacobiIntegral (α b : ℝ) (hα : -1 < α) (hb : -1 < b) (n : ℕ) :
    Continuous fun y : ℝ × ℝ ↦
      ∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg y t) * JW α b t := by
  have hc : Continuous fun y : ℝ × ℝ ↦
      JWC α b * ∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg y t) * JW α b t := by
    simp_rw [jacobi_cornerArg_integral_eq hα hb n]; fun_prop
  simpa [inv_mul_cancel_left₀ (jacobiWeightNormConst_pos hα hb).ne'] using
    hc.const_mul (JWC α b)⁻¹

/-- Univariate Jacobi integral representation of the corner partial-sum kernel
`parabolicSumKernel a b n parabolicCorner x` for `-1 < a`, `-1 / 2 < b`, and
`x ∈ parabolicBiangle`. -/
theorem parabolicSumKernel_corner_eq {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (n : ℕ) :
    parabolicSumKernel a b n parabolicCorner x =
      ((Polynomial.jacobiPoly ℝ (a + b + 1) b n).eval 1 /
          Polynomial.normalizedJacobiNormSq (a + b + 1) b n) *
        Polynomial.jacobiWeightNormConst (a + b + 1) b *
        ∫ t in (-1 : ℝ)..1,
          (Polynomial.jacobiPoly ℝ (a + b + 1) b n).eval (parabolicCornerArg x t) *
            Polynomial.jacobiWeight (a + b + 1) b t := by
  set α := a + b + 1; have hα : -1 < α := by dsimp only [α]; linarith
  have hb' : -1 < b := by linarith
  set c_top := (JP α b n).eval 1 / JN α b n
  set Q_rhs : ℝ × ℝ → ℝ := fun y ↦ c_top * JWC α b *
    ∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg y t) * JW α b t
  change parabolicSumKernel a b n parabolicCorner x = Q_rhs x
  have hdeg_mon (c : ℝ) (u v : ℕ) :
      (MC c * (1 - (MX 0 : MvPolynomial (Fin 2) ℝ)) ^ u * (1 - MX 1) ^ v).totalDegree ≤ u + v := by
    have h0 : (1 - (MX 0 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    have h1 : (1 - (MX 1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    exact (MvPolynomial.totalDegree_mul _ _).trans <| add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans <| by
        simpa [MvPolynomial.totalDegree_C] using (MvPolynomial.totalDegree_pow _ _).trans <| by
          simpa using Nat.mul_le_mul_left u h0)
      ((MvPolynomial.totalDegree_pow _ _).trans <| by simpa using Nat.mul_le_mul_left v h1)
  obtain ⟨Q_poly, hQ_deg, hQ_eval⟩ : ∃ Q_poly : MvPolynomial (Fin 2) ℝ,
      Q_poly.totalDegree ≤ n ∧ ∀ y : ℝ × ℝ, Q_rhs y = ME ![y.1, y.2] Q_poly := by
    refine ⟨MC (c_top * JB α b) * ∑ m ∈ range (n + 1), MC (cornerCm α b n m) *
      ∑ i ∈ range (m + 1),
        MC (cornerTermI α b m i) * (1 - MX 0) ^ (m - i) * (1 - MX 1) ^ i, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ (hdeg_mon _ (m - i) i).trans
        (by have := Nat.lt_succ_iff.mp (mem_range.mp hi); omega)).trans
        (Nat.lt_succ_iff.mp (mem_range.mp hm))
    · intro y; dsimp only [Q_rhs]
      rw [mul_assoc c_top, jacobi_cornerArg_integral_eq hα hb' n y, ← mul_assoc c_top]
      simp only [map_mul, map_sum, map_pow, map_sub, map_one, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_assoc]
  have hcont_mv (q : MvPolynomial (Fin 2) ℝ) : Continuous fun y : ℝ × ℝ ↦ ME ![y.1, y.2] q := by
    rw [show (fun y : ℝ × ℝ ↦ ME ![y.1, y.2] q) =
        fun y ↦ ∑ s ∈ q.support, q.coeff s * (y.1 ^ s 0 * y.2 ^ s 1) from funext fun y ↦ by
      conv_lhs => rw [q.as_sum]
      rw [map_sum]; exact sum_congr rfl fun s _ ↦ by
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]]
    fun_prop
  have hQ_cont : Continuous Q_rhs := (continuous_cornerJacobiIntegral α b hα hb' n).const_mul _
  have horth_vanish (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ n) (hp1 : ME ![1, 1] p = 0) :
      ∫ y, ME ![y.1, y.2] p * Q_rhs y ∂(parabolicMeasure a b) = 0 := by
    have hS_eval (q : MvPolynomial (Fin 2) ℝ) (y : ℝ × ℝ) :
        ME ![1 - y.1, 1 - y.2] (MvPolynomial.aeval ![1 - MX 0, 1 - MX 1] q) = ME ![y.1, y.2] q := by
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X q i hq => fin_cases i <;> simp [map_mul, hq]
    set S : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval ![1 - MX 0, 1 - MX 1] p
    have hS_zero : S.coeff 0 = 0 := by
      have h0 : ME ![0, 0] S = 0 := by
        rw [show ![0, 0] = ![1 - (1 : ℝ), 1 - (1 : ℝ)] by norm_num, hS_eval p (1, 1), hp1]
      rwa [show ![(0 : ℝ), 0] = 0 from by ext i; fin_cases i <;> rfl,
        MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h0
    have hS_deg : S.totalDegree ≤ n := by
      dsimp only [S]; conv_lhs => rw [p.as_sum]
      rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
      have hs_le : s 0 + s 1 ≤ n := le_trans (by
        simpa [MvPolynomial.totalDegree, Finsupp.sum_fintype, Fin.sum_univ_two] using
          le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) hs) hp
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simpa [← mul_assoc] using (hdeg_mon _ (s 0) (s 1)).trans hs_le
    have hexp_fn : (fun y : ℝ × ℝ ↦ ME ![y.1, y.2] p * Q_rhs y) = fun y : ℝ × ℝ ↦ ∑ d ∈ S.support,
        S.coeff d * (c_top * JWC α b) * ((1 - y.1) ^ (d 0) * (1 - y.2) ^ (d 1) *
          ∫ t in (-1 : ℝ)..1, (JP α b n).eval (parabolicCornerArg y t) * JW α b t) := by
      ext y; rw [← hS_eval p y]; change ME ![1 - y.1, 1 - y.2] S * Q_rhs y = _
      conv_lhs => lhs; rw [S.as_sum]
      rw [map_sum, sum_mul]; refine sum_congr rfl fun d _ ↦ ?_; dsimp only [Q_rhs]
      rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (subset_univ _) _
        (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hint_c := continuous_cornerJacobiIntegral α b hα hb' n
    rw [hexp_fn, MeasureTheory.integral_finsetSum S.support
        fun d _ ↦ integrable_parabolicMeasure_of_continuousOn ha hb (by fun_prop)]
    refine sum_eq_zero fun d hd ↦ ?_
    have hd_pos : 1 ≤ d 0 + d 1 := by
      by_contra h0; exact (MvPolynomial.mem_support_iff.mp hd)
        ((by ext i; fin_cases i <;> simp <;> omega : d = 0) ▸ hS_zero)
    have hd_le : d 0 + d 1 ≤ n := le_trans (by
      simpa [MvPolynomial.totalDegree, Finsupp.sum_fintype, Fin.sum_univ_two] using
        le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) hd) hS_deg
    rw [MeasureTheory.integral_const_mul, corner_jacobi_orthogonality ha hb hd_pos hd_le, mul_zero]
  have hreprod_corner (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ n) :
      ∫ y, ME ![y.1, y.2] p * Q_rhs y ∂(parabolicMeasure a b) =
        ME ![1, 1] p * ∫ y, Q_rhs y ∂(parabolicMeasure a b) := by
    set p₀ := p - MC (ME ![1, 1] p)
    have h0 := horth_vanish p₀ ((MvPolynomial.totalDegree_sub _ _).trans (max_le hp (by simp)))
      (by simp [p₀])
    have hc0 := hcont_mv p₀
    have hsplit : (fun y : ℝ × ℝ ↦ ME ![y.1, y.2] p * Q_rhs y) =
        fun y ↦ ME ![y.1, y.2] p₀ * Q_rhs y + ME ![1, 1] p * Q_rhs y := by
      ext y; simp only [p₀, map_sub, MvPolynomial.eval_C]; ring
    rw [hsplit, integral_add (integrable_parabolicMeasure_of_continuousOn ha hb (by fun_prop))
      ((integrable_parabolicMeasure_of_continuousOn ha hb hQ_cont.continuousOn).const_mul _),
      h0, zero_add, MeasureTheory.integral_const_mul]
  have hae_mem : ∀ᵐ y ∂(parabolicMeasure a b), y ∈ parabolicBiangle := by
    rw [parabolicMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_parabolicBiangle)
  have hprop (z : ℝ × ℝ) (hz : z ∈ parabolicBiangle) :
      Q_rhs z = parabolicSumKernel a b n parabolicCorner z *
        ∫ y, Q_rhs y ∂(parabolicMeasure a b) := by
    have h1 := hreprod_corner (parabolicSumKernelPoly a b n z)
      (totalDegree_parabolicSumKernelPoly_le a b n z)
    have hev1 : ME ![1, 1] (parabolicSumKernelPoly a b n z) =
        parabolicSumKernel a b n parabolicCorner z := by
      simpa [parabolicCorner_fst, parabolicCorner_snd, parabolicSumKernel_symm] using
        eval_parabolicSumKernelPoly a b n z parabolicCorner_mem_parabolicBiangle
    have hcongr : ∫ y, ME ![y.1, y.2] (parabolicSumKernelPoly a b n z) *
          Q_rhs y ∂(parabolicMeasure a b) =
        ∫ y, ME ![y.1, y.2] Q_poly * parabolicSumKernel a b n z y ∂(parabolicMeasure a b) :=
      MeasureTheory.integral_congr_ae (hae_mem.mono fun y hy ↦ by
        dsimp only; rw [eval_parabolicSumKernelPoly a b n z hy, hQ_eval y, mul_comm])
    rw [hcongr, integral_parabolicMeasure_eval_mul_parabolicSumKernel ha hb n hQ_deg hz,
      ← hQ_eval z, hev1] at h1
    exact h1
  have hQ_corner : Q_rhs parabolicCorner = ((JP α b n).eval 1) ^ 2 / JN α b n := by
    dsimp only [Q_rhs, c_top]
    simp_rw [parabolicCornerArg_corner_left, intervalIntegral.integral_const_mul,
      intervalIntegral_jacobiWeight hα hb']
    field_simp [(jacobiWeightNormConst_pos hα hb').ne', normalizedJacobiNormSq_ne_zero hα hb' n]
  have hpos_corner : 0 < parabolicSumKernel a b n parabolicCorner parabolicCorner := by
    rw [parabolicSumKernel_corner_corner_eq ha hb n, eval_one_jacobiPoly, ring_choose_add_nat_eq]
    exact div_pos (sq_pos_of_pos (div_pos (ascPochhammer_pos n (α + 1) (by linarith))
      (by exact_mod_cast n.factorial_pos))) (normalizedJacobiNormSq_pos hα hb' n)
  have hI_one : ∫ y, Q_rhs y ∂(parabolicMeasure a b) = 1 := by
    have hc := hprop parabolicCorner parabolicCorner_mem_parabolicBiangle
    rw [hQ_corner, ← parabolicSumKernel_corner_corner_eq ha hb n] at hc
    exact mul_left_cancel₀ hpos_corner.ne' (by linarith)
  rw [hprop x hx, hI_one, mul_one]

/-- Univariate Jacobi Cesàro `(C, δ - 1)` integral representation of the corner Cesàro `(C, δ)`
kernel `parabolicCesaroKernel a b δ n parabolicCorner x` for `-1 < a`, `-1 / 2 < b`, `0 < δ`, and
`x ∈ parabolicBiangle`. -/
theorem parabolicCesaroKernel_corner_eq {a b δ : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (hδ : 0 < δ) {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (n : ℕ) :
    parabolicCesaroKernel a b δ n parabolicCorner x =
      (δ / ((n : ℝ) + δ)) * Polynomial.jacobiWeightNormConst (a + b + 1) b *
        ∫ t in (-1 : ℝ)..1,
          Polynomial.jacobiCesaroKernel (a + b + 1) b (δ - 1) n 1 (parabolicCornerArg x t) *
            Polynomial.jacobiWeight (a + b + 1) b t := by
  set α := a + b + 1; have hα : -1 < α := by dsimp only [α]; linarith
  have hb' : -1 < b := by linarith
  have hcho_rel : (Ring.choose (δ + n) n)⁻¹ =
      (δ / ((n : ℝ) + δ)) * (Ring.choose (δ - 1 + n) n)⁻¹ := by
    rw [ring_choose_add_nat_eq δ n, ring_choose_add_nat_eq (δ - 1) n, show δ - 1 + 1 = δ by ring]
    have hstep : δ * poch(n, δ + 1) = poch(n, δ) * ((n : ℝ) + δ) := by
      linarith [TauCeti.ascPochhammer_succ_eval_left n δ, ascPochhammer_succ_eval n δ]
    have := (ascPochhammer_pos n δ hδ).ne'
    have := (ascPochhammer_pos n (δ + 1) (by linarith)).ne'
    have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have : (n : ℝ) + δ ≠ 0 := by positivity
    field_simp (discharger := first | assumption | positivity); linarith
  rw [parabolicCesaroKernel_def, hcho_rel]
  simp_rw [parabolicSumKernel_corner_eq ha hb hx, jacobiCesaroKernel_def,
    mul_assoc (Ring.choose (δ - 1 + (n : ℝ)) n)⁻¹, intervalIntegral.integral_const_mul, sum_mul]
  have hc_arg : Continuous (parabolicCornerArg x) := by
    rw [show parabolicCornerArg x = _ from funext (parabolicCornerArg_def x)]; fun_prop
  let fn (m : ℕ) (t : ℝ) : ℝ := Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
    ((JP α b m).eval 1 * (JP α b m).eval (parabolicCornerArg x t) / JN α b m) * JW α b t
  have hint : ∀ m ∈ range (n + 1), IntervalIntegrable (fn m) volume (-1) 1 := fun m _ ↦
    (intervalIntegrable_jacobiWeight_mul hα hb' (f := fun t ↦
      Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
        ((JP α b m).eval 1 * (JP α b m).eval (parabolicCornerArg x t) / JN α b m))
      (by have : Continuous fun t ↦ (JP α b m).eval (parabolicCornerArg x t) :=
            (JP α b m).continuous.comp hc_arg
          fun_prop)).congr fun _ _ ↦ by dsimp only [fn]; rw [jacobiWeight_def]; ring
  change _ = _ * (_ * ∫ t in (-1 : ℝ)..1, ∑ m ∈ range (n + 1), fn m t)
  rw [intervalIntegral.integral_finsetSum hint]
  have hsum_eq : ∑ m ∈ range (n + 1), Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
        (((JP α b m).eval 1 / JN α b m) * JWC α b *
          ∫ t in (-1 : ℝ)..1, (JP α b m).eval (parabolicCornerArg x t) * JW α b t) =
      JWC α b * ∑ m ∈ range (n + 1), ∫ t in (-1 : ℝ)..1, fn m t := by
    rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    have hi : ∫ t in (-1 : ℝ)..1, fn m t = (Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
          ((JP α b m).eval 1 / JN α b m)) *
          ∫ t in (-1 : ℝ)..1, (JP α b m).eval (parabolicCornerArg x t) * JW α b t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [fn]; ring
    rw [hi]; ring
  dsimp only [α] at hsum_eq ⊢; rw [hsum_eq]; ring

end CornerKernelIdentity

end ParabolicBiangle
