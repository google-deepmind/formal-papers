module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.BestApprox
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs

import PaperLib.Analysis.Approximation.WeightedJacobiL1.Bernstein
import PaperLib.Analysis.Approximation.WeightedJacobiL1.FejerConvolution
import PaperLib.Analysis.Approximation.WeightedJacobiL1.FejerKernel
import PaperLib.Analysis.Approximation.WeightedJacobiL1.Hardy
import PaperLib.Analysis.Approximation.WeightedJacobiL1.HardyLp
import PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Weighted $L^p([-1, 1])$ and $L^1([-1, 1])$ Favard Approximation Theorems

Establishes weighted $L^p([-1, 1])$ and $L^1([-1, 1])$ Favard approximation inequalities for
Jacobi weights `jacobiWeight α β` (`1 ≤ p`, `-1 < p * α`, `-1 < p * β`), following
Mastroianni--Milovanović and Mastroianni--Russo.

## Main declarations

* **Weighted $L^p$ Favard polynomial approximation**: `Polynomial.exists_pos_favard_poly_lp`,
  constructing degree-`≤ n` polynomials `P` via endpoint clamping and Fejér-power trigonometric
  convolution with error `O(n⁻¹) * ‖deriv h‖_{L^p(φ w^{α,β})}` for `h ∈ W_1^p(w^{α,β})`.
* **Simultaneous weighted $L^1$ Favard approximation**:
  `Polynomial.exists_pos_simultaneous_favard_of_memWeightedSobolev`, simultaneously bounding
  both `‖h - P‖_{L¹(w^{α,β})}` and `‖deriv h - P'‖_{L¹(φ w^{α,β})}` for
  `h ∈ W_1^1(w^{α,β})`.
* **Favard best-error inequalities**: `Polynomial.exists_pos_bestWeightedPolyError_favard_step`
  (single derivative step `n ≥ 1`) and
  `Polynomial.exists_pos_bestWeightedPolyError_favard_iterated` (order-`r` iterated step
  `n ≥ r`).
* **Mastroianni--Russo weighted $L^1$ derivative-error inequalities**:
  `Polynomial.weightedL1Norm_deriv_sub_poly_le` (`r = 1`) and
  `Polynomial.weightedL1Norm_iteratedDeriv_sub_poly_le` (`r ≥ 1`).
* **Concrete witness**: `Polynomial.bestWeightedPolyError_favard_witness` at `α = 0`, `β = 0`,
  `p = 1`, `n = 1`, `f(t) = t^2`.

## References

* Z. Ditzian and V. Totik, *Moduli of Smoothness*, Springer, 1987.
* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* G. Mastroianni and M. G. Russo, *Weighted Marcinkiewicz inequalities and boundedness of the
  Lagrange operator*, Constr. Approx. **32** (2010), 217–246.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Polynomial antiderivative and $W_1^p$ helper lemmas -/

private lemma memWeightedSobolev_one_poly_lp {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) (R : ℝ[X]) :
    MemWeightedSobolev (jacobiWeight α β) p 1 (fun t ↦ R.eval t) := by
  rw [memWeightedSobolev_one_iff]
  refine ⟨memWeightedLp_poly_jacobiWeight hp hα hβ R, ?_, ?_⟩
  · exact ContinuousOn.acOnOpenUnitInterval_of_hasDerivAt R.continuous.continuousOn
      (fun t _ ↦ R.hasDerivAt t)
      fun a b _ _ _ ↦ R.derivative.continuous.intervalIntegrable a b
  · have hderiv : deriv (fun t ↦ R.eval t) = fun t ↦ R.derivative.eval t :=
      _root_.funext fun t ↦ (R.hasDerivAt t).deriv
    rw [hderiv]
    simpa only [pow_one] using
      (memWeightedLp_poly_jacobiWeight hp hα hβ R.derivative).mul_jacobiPhi_pow 1

private def polyAntideriv (Q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), C (Q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)

private lemma natDegree_polyAntideriv_le (Q : ℝ[X]) :
    (polyAntideriv Q).natDegree ≤ Q.natDegree + 1 := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hk)

private lemma derivative_polyAntideriv (Q : ℝ[X]) : (polyAntideriv Q).derivative = Q := by
  simp only [polyAntideriv, derivative_sum]
  calc ∑ k ∈ Finset.range (Q.natDegree + 1),
        (C (Q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).derivative
      = ∑ k ∈ Finset.range (Q.natDegree + 1), C (Q.coeff k) * X ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
            Nat.add_sub_cancel, ← mul_assoc, Nat.cast_add, Nat.cast_one, ← C_mul]
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          rw [div_mul_cancel₀ _ hk1]
    _ = Q := by
          simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
          exact (Q.as_sum_range' (Q.natDegree + 1) (Nat.lt_succ_self _)).symm

private lemma weightedLpNorm_deriv_sub_polyAntideriv_eq {w : ℝ → ℝ} {p : ℝ} {f : ℝ → ℝ}
    (hfAC : ACOnOpenUnitInterval f) (Q : ℝ[X]) :
    weightedLpNorm w p (deriv (fun t ↦ f t - (polyAntideriv Q).eval t)) =
      weightedLpNorm w p (fun t ↦ deriv f t - Q.eval t) := by
  refine weightedLpNorm_congr_ae ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [hfAC.ae_differentiableAt] with t htd
  have hd : HasDerivAt (fun x ↦ f x - (polyAntideriv Q).eval x)
      (deriv f t - Q.eval t) t := by
    simpa only [derivative_polyAntideriv] using
      htd.hasDerivAt.fun_sub ((polyAntideriv Q).hasDerivAt t)
  exact hd.deriv

private lemma ae_jacobiPhi_pow_succ_mul_jacobiWeight_Ioc (α β : ℝ) (r : ℕ) :
    (fun t ↦ jacobiPhi t ^ r * jacobiWeight (α + 1 / 2) (β + 1 / 2) t) =ᵐ[
      volume.restrict (Ioc (-1 : ℝ) 1)]
      fun t ↦ jacobiPhi t ^ (r + 1) * jacobiWeight α β t := by
  filter_upwards [ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1] with t ht
  simp only [pow_one, Nat.cast_one] at ht
  rw [← ht, pow_succ, mul_assoc]

/-! ### Section 2: Weighted $L^p$ and simultaneous $L^1$ Favard approximation -/

/-- **Weighted $L^p([-1, 1])$ Favard polynomial approximation theorem**: for `1 ≤ p`,
`-1 < p * α`, `-1 < p * β`, there exists `C > 0` depending only on `α, β, p` such that every
`h ∈ W_1^p(w^{α,β})` and every `n ≥ 1` admit a real polynomial `P` of degree `≤ n` satisfying
`‖h - P‖_{L^p(w^{α,β})} ≤ C / n * ‖deriv h‖_{L^p(φ w^{α,β})}`. -/
theorem exists_pos_favard_poly_lp {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {h : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) p 1 h →
      ∃ P : ℝ[X], P.natDegree ≤ n ∧
        weightedLpNorm (jacobiWeight α β) p (fun t ↦ h t - P.eval t) ≤
          C / (n : ℝ) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
  have hp_pos : 0 < p := by linarith
  set A : ℝ := 2 * p * α + 1
  set B : ℝ := 2 * p * β + 1
  have hA : -1 < A := by dsimp [A]; linarith
  have hB : -1 < B := by dsimp [B]; linarith
  set s : ℕ := Nat.ceil ((|A| + |B| + p + 4) / 2)
  have hs_rpow : |A| + |B| + p + 3 ≤ 2 * (s : ℝ) := by
    have hceil : (|A| + |B| + p + 4) / 2 ≤ (s : ℝ) := Nat.le_ceil _
    linarith
  have hs_ge3 : 3 ≤ s := by
    have hceil : (|A| + |B| + p + 4) / 2 ≤ (s : ℝ) := Nat.le_ceil _
    have hs_gt2 : (2 : ℝ) < (s : ℝ) := by
      have : 0 ≤ |A| := abs_nonneg _
      have : 0 ≤ |B| := abs_nonneg _
      linarith
    exact_mod_cast (by
      by_contra hlt
      have hs_le : s ≤ 2 := by omega
      have hs_r : (s : ℝ) ≤ 2 := by exact_mod_cast hs_le
      linarith : (3 : ℕ) ≤ s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  obtain ⟨C_H, hC_H, hHardy⟩ := weightedLpNorm_le_of_acOnOpenUnitInterval_zero hp hα hβ
  obtain ⟨C_T, hC_T, hTail⟩ := clamped_tail_bound_lp hp hα hβ
  obtain ⟨C_F, hC_F, hFejer⟩ := fejerConv_sub_jacobiTrigWeight_rpow_le hp hA hB hs_rpow
  set C : ℝ := max (C_H * (s : ℝ)) ((C_T / 2 + C_F ^ (1 / p)) * (s : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hC_H hs_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {n} hn {h} hh_sob ↦ ?_⟩
  have hh_unpack := (memWeightedSobolev_one_iff _ _ _).mp hh_sob
  rcases hh_unpack with ⟨hh_Lp, hh_AC, hh'_Lp⟩
  have hh'_nn : 0 ≤ weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) :=
    weightedLpNorm_nonneg _ _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases lt_or_ge n s with hns | hsn
  · refine ⟨Polynomial.C (h 0), by simp, ?_⟩
    set g : ℝ → ℝ := fun t ↦ h t - h 0
    have hg_AC : ACOnOpenUnitInterval g := hh_AC.sub (.const (h 0))
    have hg0 : g 0 = 0 := sub_self (h 0)
    have hg_deriv : deriv g = deriv h := by ext t; exact deriv_sub_const (h 0)
    have hg'_Lp : MemWeightedLp (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv g) := by
      rwa [hg_deriv]
    obtain ⟨_, hbd⟩ := hHardy hg_AC hg0 hg'_Lp
    rw [hg_deriv] at hbd
    have hsn_ge1 : 1 ≤ (s : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos, one_mul]
      exact_mod_cast hns.le
    calc weightedLpNorm (jacobiWeight α β) p (fun t ↦ h t - (Polynomial.C (h 0)).eval t)
        = weightedLpNorm (jacobiWeight α β) p g := by simp [g]
      _ ≤ C_H * weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := hbd
      _ ≤ (C_H * ((s : ℝ) / (n : ℝ))) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
          gcongr; exact le_mul_of_one_le_right hC_H.le hsn_ge1
      _ = (C_H * (s : ℝ)) / (n : ℝ) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by ring
      _ ≤ C / (n : ℝ) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
          gcongr; exact le_max_left _ _
  · set m : ℕ := n / s + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsm_deg : s * (m - 1) ≤ n := by
      change s * (n / s + 1 - 1) ≤ n
      rw [Nat.add_sub_cancel]
      exact Nat.mul_div_le n s
    have hn_le_sm : (n : ℝ) ≤ (s : ℝ) * (m : ℝ) := by
      have hlt : n < s * m := Nat.lt_mul_div_succ n (by omega)
      exact_mod_cast hlt.le
    have hm_inv_le : (m : ℝ)⁻¹ ≤ (s : ℝ) / (n : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hm_pos hn_pos, one_mul]
      exact hn_le_sm
    set δ : ℝ := 1 / (4 * (m : ℝ) ^ 2)
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 4 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hδ_half : δ ^ (1 / 2 : ℝ) = (2 * (m : ℝ))⁻¹ := by
      have heq : δ = ((2 * (m : ℝ))⁻¹) ^ (2 : ℕ) := by
        dsimp [δ]; rw [inv_pow, mul_pow, one_div]; norm_num
      rw [heq, ← Real.rpow_natCast ((2 * (m : ℝ))⁻¹) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    obtain ⟨hH_cont, hH_even, hH_per, _, _, hD_int, hDp_int, hftc, _, hD_supp, hD_norm⟩ :=
      clampedCos_primitive_and_lp_norm hp hh_AC hh'_Lp hδ0 hδ1
    obtain ⟨hcl_mem, hsub_mem, htail_bd⟩ := hTail hδ0 hδ1 hh_sob
    obtain ⟨P, hP_deg, hP_eval⟩ := fejerConv_eq_poly_eval_cos hm hH_cont hH_even hH_per
    refine ⟨P, hP_deg.trans hsm_deg, ?_⟩
    set h_cl : ℝ → ℝ := fun t ↦ h (clampUnit δ t)
    have hcl_sub_mem : MemWeightedLp (jacobiWeight α β) p (fun t ↦ h_cl t - P.eval t) :=
      hcl_mem.sub (memWeightedLp_poly_jacobiWeight hp hα hβ P)
    have htrig := (weightedLpNorm_jacobiWeight_rpow_eq_integral_trig hp hcl_sub_mem).2
    have hfejer := hFejer hm hH_cont hH_per hD_int hDp_int hftc
      (by simpa [δ] using hD_supp)
    have h2pos : (0 : ℝ) < 2 ^ (p * α + p * β) := Real.rpow_pos_of_pos two_pos _
    have hpow_le :
        weightedLpNorm (jacobiWeight α β) p (fun t ↦ h_cl t - P.eval t) ^ p ≤
          C_F * (m : ℝ) ^ (-p) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) ^ p := by
      have hint_eq :
          ∫ θ in (-Real.pi)..Real.pi,
            |h_cl (Real.cos θ) - P.eval (Real.cos θ)| ^ p * jacobiTrigWeight A B θ =
            ∫ θ in (-Real.pi)..Real.pi,
              |h (clampUnit δ (Real.cos θ)) - fejerConv m s (fun u ↦ h (clampUnit δ (Real.cos u)))
                θ| ^ p * jacobiTrigWeight A B θ :=
        intervalIntegral.integral_congr fun θ _ ↦ by rw [hP_eval θ]
      rw [htrig, hint_eq]
      calc 2 ^ (p * α + p * β) *
            ∫ θ in (-Real.pi)..Real.pi,
              |h (clampUnit δ (Real.cos θ)) - fejerConv m s (fun u ↦ h (clampUnit δ (Real.cos u)))
                θ| ^ p * jacobiTrigWeight A B θ
          ≤ 2 ^ (p * α + p * β) *
              (C_F * (m : ℝ) ^ (-p) *
                ∫ u in (-Real.pi)..Real.pi,
                  |-(Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos u) * Real.sin u| ^ p *
                    jacobiTrigWeight A B u) :=
            mul_le_mul_of_nonneg_left hfejer.2 h2pos.le
        _ = C_F * (m : ℝ) ^ (-p) *
              (2 ^ (p * α + p * β) *
                ∫ u in (-Real.pi)..Real.pi,
                  |-(Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos u) * Real.sin u| ^ p *
                    jacobiTrigWeight A B u) := by ring
        _ ≤ C_F * (m : ℝ) ^ (-p) *
              weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) ^ p :=
            mul_le_mul_of_nonneg_left hD_norm (by positivity)
    have hcl_sub_bd :
        weightedLpNorm (jacobiWeight α β) p (fun t ↦ h_cl t - P.eval t) ≤
          C_F ^ (1 / p) * (m : ℝ)⁻¹ *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
      have hnn1 : 0 ≤ weightedLpNorm (jacobiWeight α β) p (fun t ↦ h_cl t - P.eval t) :=
        weightedLpNorm_nonneg _ _ _
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hnn1 p) hpow_le (by positivity : 0 ≤ 1 / p)
      rw [← Real.rpow_mul hnn1, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrp
      have hrp_rhs :
          (C_F * (m : ℝ) ^ (-p) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) ^ p) ^
              (1 / p) =
            C_F ^ (1 / p) * (m : ℝ)⁻¹ *
              weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hh'_nn p),
          Real.mul_rpow hC_F.le (Real.rpow_nonneg hm_pos.le _),
          ← Real.rpow_mul hm_pos.le, neg_mul, mul_one_div_cancel hp_pos.ne', Real.rpow_neg_one,
          ← Real.rpow_mul hh'_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      exact hrp.trans_eq hrp_rhs
    have htri := weightedLpNorm_add_le hsub_mem hcl_sub_mem
    have hsub_eq : (fun t ↦ h t - h_cl t) + (fun t ↦ h_cl t - P.eval t) =
        fun t ↦ h t - P.eval t := by
      ext t; simp [Pi.add_apply]
    rw [hsub_eq] at htri
    rw [hδ_half] at htail_bd
    calc weightedLpNorm (jacobiWeight α β) p (fun t ↦ h t - P.eval t)
        ≤ weightedLpNorm (jacobiWeight α β) p (fun t ↦ h t - h_cl t) +
            weightedLpNorm (jacobiWeight α β) p (fun t ↦ h_cl t - P.eval t) := htri
      _ ≤ C_T * (2 * (m : ℝ))⁻¹ *
              weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) +
            C_F ^ (1 / p) * (m : ℝ)⁻¹ *
              weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) :=
          add_le_add htail_bd hcl_sub_bd
      _ = (C_T / 2 + C_F ^ (1 / p)) * (m : ℝ)⁻¹ *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
          rw [mul_inv]; ring
      _ ≤ (C_T / 2 + C_F ^ (1 / p)) * ((s : ℝ) / (n : ℝ)) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
          gcongr
      _ = ((C_T / 2 + C_F ^ (1 / p)) * (s : ℝ)) / (n : ℝ) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by ring
      _ ≤ C / (n : ℝ) *
            weightedLpNorm (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (deriv h) := by
          gcongr; exact le_max_right _ _

/-- **Simultaneous weighted $L^1([-1, 1])$ Favard polynomial approximation**: for `-1 < α` and
`-1 < β`, there exists `C > 0` depending only on `α, β` such that every `h ∈ W_1^1(w^{α,β})`
and every `n ≥ 1` admit a real polynomial `P` of degree `≤ n` simultaneously satisfying
`‖h - P‖_{L¹(w^{α,β})} ≤ C / n * ‖deriv h‖_{L¹(φ w^{α,β})}` and
`‖deriv h - P'‖_{L¹(φ w^{α,β})} ≤ C * ‖deriv h‖_{L¹(φ w^{α,β})}`. -/
theorem exists_pos_simultaneous_favard_of_memWeightedSobolev {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {h : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 1 h →
      ∃ P : ℝ[X], P.natDegree ≤ n ∧
        weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - P.eval t) ≤
          C / (n : ℝ) *
            weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) ∧
        weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ deriv h t - P.derivative.eval t) ≤
          C * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
  set A : ℝ := 2 * α + 1
  set B : ℝ := 2 * β + 1
  have hA : -1 < A := by dsimp [A]; linarith
  have hB : -1 < B := by dsimp [B]; linarith
  set s : ℕ := Nat.ceil ((|A| + |B| + 5) / 2)
  have hs4 : |A| + |B| + 4 ≤ 2 * (s : ℝ) := by
    have hceil : (|A| + |B| + 5) / 2 ≤ (s : ℝ) := Nat.le_ceil _
    linarith
  have hs3 : |A| + |B| + 3 ≤ 2 * (s : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have hceil : (|A| + |B| + 5) / 2 ≤ (s : ℝ) := Nat.le_ceil _
    have : 0 ≤ |A| := abs_nonneg _
    have : 0 ≤ |B| := abs_nonneg _
    linarith
  obtain ⟨C_H, hC_H, hHardy⟩ := weightedL1Norm_le_of_acOnOpenUnitInterval_zero hα hβ
  set C_T : ℝ :=
    max (max 1 ((2 : ℝ) ^ β) / (α + 1) * (min 1 ((2 : ℝ) ^ (β + 1 / 2)))⁻¹)
        (max 1 ((2 : ℝ) ^ α) / (β + 1) * (min 1 ((2 : ℝ) ^ (α + 1 / 2)))⁻¹)
  have hC_T : 0 < C_T := by
    dsimp [C_T]
    have hα1 : 0 < α + 1 := by linarith
    exact lt_max_of_lt_left (by positivity)
  obtain ⟨C_F, hC_F, hFejer⟩ := fejerConv_sub_jacobiTrigWeight_le hA hB hs4
  obtain ⟨C_D, hC_D, hFejerD⟩ := fejerConv_deriv_jacobiTrigWeight_le hA hB hs3
  set C : ℝ := max (max (C_H * (s : ℝ)) ((C_T / 2 + C_F) * (s : ℝ))) (1 + C_D)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {n} hn {h} hh_sob ↦ ?_⟩
  have hh_unpack := (memWeightedSobolev_one_iff _ _ _).mp hh_sob
  rcases hh_unpack with ⟨_, hh_AC, hh'_Lp⟩
  have hh' : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) :=
    (memWeightedL1_iff_memWeightedLp_one _ _).mpr hh'_Lp
  have hh'_nn : 0 ≤ weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) :=
    weightedL1Norm_nonneg _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases lt_or_ge n s with hns | hsn
  · refine ⟨Polynomial.C (h 0), by simp, ?_, ?_⟩
    · set g : ℝ → ℝ := fun t ↦ h t - h 0
      have hg_AC : ACOnOpenUnitInterval g := hh_AC.sub (.const (h 0))
      have hg_deriv : deriv g = deriv h := by ext t; exact deriv_sub_const (h 0)
      obtain ⟨_, hbd⟩ := hHardy hg_AC (sub_self (h 0)) (by rwa [hg_deriv])
      rw [hg_deriv] at hbd
      have hsn_ge1 : 1 ≤ (s : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos, one_mul]
        exact_mod_cast hns.le
      calc weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - (Polynomial.C (h 0)).eval t)
          = weightedL1Norm (jacobiWeight α β) g := by simp [g]
        _ ≤ C_H * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := hbd
        _ ≤ (C_H * ((s : ℝ) / (n : ℝ))) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
            gcongr; exact le_mul_of_one_le_right hC_H.le hsn_ge1
        _ = (C_H * (s : ℝ)) / (n : ℝ) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by ring
        _ ≤ C / (n : ℝ) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
            gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
    · simp only [derivative_C, eval_zero, sub_zero]
      exact le_mul_of_one_le_left hh'_nn (le_trans (by linarith) (le_max_right _ _))
  · set m : ℕ := n / s + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsm_deg : s * (m - 1) ≤ n := by
      change s * (n / s + 1 - 1) ≤ n
      rw [Nat.add_sub_cancel]
      exact Nat.mul_div_le n s
    have hn_le_sm : (n : ℝ) ≤ (s : ℝ) * (m : ℝ) := by
      have hs_nat : 0 < s := by exact_mod_cast hs_pos
      have hlt : n < s * m := Nat.lt_mul_div_succ n hs_nat
      exact_mod_cast hlt.le
    have hm_inv_le : (m : ℝ)⁻¹ ≤ (s : ℝ) / (n : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hm_pos hn_pos, one_mul]
      exact hn_le_sm
    set δ : ℝ := 1 / (4 * (m : ℝ) ^ 2)
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 4 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hδ_half : δ ^ (1 / 2 : ℝ) = (2 * (m : ℝ))⁻¹ := by
      have heq : δ = ((2 * (m : ℝ))⁻¹) ^ (2 : ℕ) := by
        dsimp [δ]; rw [inv_pow, mul_pow, one_div]; norm_num
      rw [heq, ← Real.rpow_natCast ((2 * (m : ℝ))⁻¹) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    obtain ⟨hH_cont, hH_even, hH_per, _, hD_per, hD_int, hftc, hH_ac, hD_supp, hD_norm⟩ :=
      clampedCos_primitive_and_norm hh_AC hh' hδ0 hδ1
    obtain ⟨hcl_mem, hsub_mem, htail_bd⟩ := clamped_tail_bound hα hβ hδ0 hδ1 hh_sob
    obtain ⟨P, hP_deg, hP_eval⟩ := fejerConv_eq_poly_eval_cos hm hH_cont hH_even hH_per
    refine ⟨P, hP_deg.trans hsm_deg, ?_, ?_⟩
    · set h_cl : ℝ → ℝ := fun t ↦ h (clampUnit δ t)
      have hcl_sub_mem : MemWeightedL1 (jacobiWeight α β) (fun t ↦ h_cl t - P.eval t) :=
        hcl_mem.sub (weightedL1Norm_poly_mem hα hβ P)
      have htrig := (weightedL1Norm_jacobiWeight_eq_integral_trig_of_memWeightedL1 hcl_sub_mem).2
      have hfejer := hFejer hm hH_cont hH_per hD_int hftc (by simpa [δ] using hD_supp)
      have h2pos : (0 : ℝ) < 2 ^ (α + β) := Real.rpow_pos_of_pos two_pos _
      have hcl_sub_bd :
          weightedL1Norm (jacobiWeight α β) (fun t ↦ h_cl t - P.eval t) ≤
            C_F * (m : ℝ)⁻¹ *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
        have hint_eq :
            ∫ θ in (-Real.pi)..Real.pi,
              |h_cl (Real.cos θ) - P.eval (Real.cos θ)| * jacobiTrigWeight A B θ =
              ∫ θ in (-Real.pi)..Real.pi,
                |h (clampUnit δ (Real.cos θ)) - fejerConv m s (fun u ↦ h (clampUnit δ (Real.cos u)))
                  θ| * jacobiTrigWeight A B θ :=
          intervalIntegral.integral_congr fun θ _ ↦ by rw [hP_eval θ]
        rw [htrig, hint_eq]
        calc 2 ^ (α + β) *
              ∫ θ in (-Real.pi)..Real.pi,
                |h (clampUnit δ (Real.cos θ)) - fejerConv m s
                  (fun u ↦ h (clampUnit δ (Real.cos u))) θ| * jacobiTrigWeight A B θ
            ≤ 2 ^ (α + β) *
                (C_F * (m : ℝ)⁻¹ *
                  ∫ u in (-Real.pi)..Real.pi,
                    |-(Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos u) * Real.sin u| *
                      jacobiTrigWeight A B u) :=
              mul_le_mul_of_nonneg_left hfejer.2 h2pos.le
          _ = C_F * (m : ℝ)⁻¹ *
                (2 ^ (α + β) *
                  ∫ u in (-Real.pi)..Real.pi,
                    |-(Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos u) * Real.sin u| *
                      jacobiTrigWeight A B u) := by ring
          _ ≤ C_F * (m : ℝ)⁻¹ *
                weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) :=
              mul_le_mul_of_nonneg_left hD_norm (by positivity)
      have htri := weightedL1Norm_add_le hsub_mem hcl_sub_mem
      have hsub_eq : (fun t ↦ h t - h_cl t) + (fun t ↦ h_cl t - P.eval t) =
          fun t ↦ h t - P.eval t := by
        ext t; simp [Pi.add_apply]
      rw [hsub_eq] at htri
      rw [hδ_half] at htail_bd
      calc weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - P.eval t)
          ≤ weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - h_cl t) +
              weightedL1Norm (jacobiWeight α β) (fun t ↦ h_cl t - P.eval t) := htri
        _ ≤ C_T * (2 * (m : ℝ))⁻¹ *
                weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) +
              C_F * (m : ℝ)⁻¹ *
                weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) :=
            add_le_add htail_bd hcl_sub_bd
        _ = (C_T / 2 + C_F) * (m : ℝ)⁻¹ *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
            rw [mul_inv]; ring
        _ ≤ (C_T / 2 + C_F) * ((s : ℝ) / (n : ℝ)) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
            gcongr
        _ = ((C_T / 2 + C_F) * (s : ℝ)) / (n : ℝ) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by ring
        _ ≤ C / (n : ℝ) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
            gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
    · set H : ℝ → ℝ := fun u ↦ h (clampUnit δ (Real.cos u))
      set D : ℝ → ℝ :=
        fun u ↦ -(Ioo (-1 + δ) (1 - δ)).indicator (deriv h) (Real.cos u) * Real.sin u
      have hderiv_conv : ∀ θ : ℝ,
          P.derivative.eval (Real.cos θ) * (-Real.sin θ) = fejerConv m s D θ := fun θ ↦ by
        have h1 : HasDerivAt (fejerConv m s H)
            (P.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
          ((P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ (hP_eval t).symm)
        have h2 : HasDerivAt (fejerConv m s H) (fejerConv m s D θ) θ := by
          simpa only [← fejerConv_apply m s D θ] using
            hasDerivAt_fejerConv_ibp (m := m) (s := s) hH_cont hH_per hD_int hftc
              (hH_ac (-Real.pi) Real.pi) θ
        exact h1.unique h2
      have hfejerD := hFejerD hm hD_per hD_int (by simpa [δ] using hD_supp)
      have h2pos : (0 : ℝ) < 2 ^ (α + β) := Real.rpow_pos_of_pos two_pos _
      have hP'_bd :
          weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
              (fun t ↦ P.derivative.eval t) ≤
            C_D * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
        rw [weightedL1Norm_jacobiPhi_mul_jacobiWeight_eq_integral_trig hα hβ P]
        have hint_eq :
            ∫ θ in (-Real.pi)..Real.pi,
              |P.derivative.eval (Real.cos θ) * (-Real.sin θ)| * jacobiTrigWeight A B θ =
              ∫ θ in (-Real.pi)..Real.pi, |fejerConv m s D θ| * jacobiTrigWeight A B θ :=
          intervalIntegral.integral_congr fun θ _ ↦ by rw [hderiv_conv θ]
        rw [hint_eq]
        calc 2 ^ (α + β) *
              ∫ θ in (-Real.pi)..Real.pi, |fejerConv m s D θ| * jacobiTrigWeight A B θ
            ≤ 2 ^ (α + β) *
                (C_D * ∫ u in (-Real.pi)..Real.pi, |D u| * jacobiTrigWeight A B u) :=
              mul_le_mul_of_nonneg_left hfejerD.2 h2pos.le
          _ = C_D * (2 ^ (α + β) *
                ∫ u in (-Real.pi)..Real.pi, |D u| * jacobiTrigWeight A B u) := by ring
          _ ≤ C_D * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) :=
              mul_le_mul_of_nonneg_left hD_norm hC_D.le
      have hP'_mem :
          MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ P.derivative.eval t) := by
        simpa only [pow_one] using (weightedL1Norm_poly_mem hα hβ P.derivative).mul_jacobiPhi_pow 1
      have htri := weightedL1Norm_sub_le hh' hP'_mem
      calc weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
              (fun t ↦ deriv h t - P.derivative.eval t)
          ≤ weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) +
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
                (fun t ↦ P.derivative.eval t) := htri
        _ ≤ weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) +
              C_D * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) :=
            add_le_add le_rfl hP'_bd
        _ = (1 + C_D) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
            ring
        _ ≤ C * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) := by
            gcongr; exact le_max_right _ _

/-! ### Section 3: Favard best-error inequalities -/

/-- **Favard's single-step best-approximation inequality** for `1 ≤ p < ∞`, `-1 < p * α`,
`-1 < p * β`: there exists `C > 0` depending only on `α, β, p` such that every `n ≥ 1` and
`f ∈ W_1^p(w^{α,β})` satisfy
`E_n(f)_{w^{α,β}, p} ≤ C / n * E_{n-1}(deriv f)_{φ w^{α,β}, p}`. -/
theorem exists_pos_bestWeightedPolyError_favard_step {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) p 1 f →
      bestWeightedPolyError (jacobiWeight α β) p n f ≤
        C / (n : ℝ) * bestWeightedPolyError
          (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (n - 1) (deriv f) := by
  obtain ⟨C, hC_pos, hfav⟩ := exists_pos_favard_poly_lp hp hα hβ
  refine ⟨C, hC_pos, fun {n} hn {f} hf_sob ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hCn_pos : 0 < C / (n : ℝ) := div_pos hC_pos hn_pos
  rw [← inv_mul_le_iff₀ hCn_pos]
  refine le_bestWeightedPolyError_iff.mpr fun Q hQ ↦ ?_
  rw [inv_mul_le_iff₀ hCn_pos]
  set R : ℝ[X] := polyAntideriv Q
  set h : ℝ → ℝ := fun t ↦ f t - R.eval t
  have hR_deg : R.natDegree ≤ n := (natDegree_polyAntideriv_le Q).trans (by omega)
  have hh_sob : MemWeightedSobolev (jacobiWeight α β) p 1 h :=
    hf_sob.sub (memWeightedSobolev_one_poly_lp hp hα hβ R)
  obtain ⟨P, hP_deg, hP_bd⟩ := hfav hn hh_sob
  have hPR_deg : (P + R).natDegree ≤ n := (natDegree_add_le P R).trans (max_le hP_deg hR_deg)
  have herr := bestWeightedPolyError_le_weightedLpNorm_sub (w := jacobiWeight α β) (p := p)
    (f := f) hPR_deg
  have hdiff : (fun t ↦ f t - (P + R).eval t) = fun t ↦ h t - P.eval t := by
    ext t; simp [h]; ring
  rw [hdiff] at herr
  have hf_AC : ACOnOpenUnitInterval f := ((memWeightedSobolev_one_iff _ _ _).mp hf_sob).2.1
  rw [weightedLpNorm_deriv_sub_polyAntideriv_eq hf_AC Q] at hP_bd
  exact herr.trans hP_bd

/-- **Iterated Favard best-approximation inequality** of order `r ≥ 1` for `1 ≤ p < ∞`,
`-1 < p * α`, `-1 < p * β`: there exists `C > 0` depending only on `α, β, p, r` such that every
`n ≥ r` and `f ∈ W_r^p(w^{α,β})` satisfy
`E_n(f)_{w^{α,β}, p} ≤ C / n^r * E_{n-r}(f^{(r)})_{φ^r w^{α,β}, p}`. -/
theorem exists_pos_bestWeightedPolyError_favard_iterated {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ}, r ≤ n → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) p r f →
      bestWeightedPolyError (jacobiWeight α β) p n f ≤
        C / (n : ℝ) ^ r * bestWeightedPolyError
          (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) p (n - r) (iteratedDeriv r f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k generalizing α β with
  | zero =>
    obtain ⟨C, hC_pos, hstep⟩ := exists_pos_bestWeightedPolyError_favard_step hp hα hβ
    refine ⟨C, hC_pos, fun {n} hn {f} hf_sob ↦ ?_⟩
    simpa [pow_one, iteratedDeriv_one] using hstep hn hf_sob
  | succ k ih =>
    set r' : ℕ := k + 1
    have hr' : 1 ≤ r' := Nat.succ_le_succ (Nat.zero_le _)
    have hp_nn : 0 ≤ p := by linarith
    have hα' : -1 < p * (α + 1 / 2) := by nlinarith
    have hβ' : -1 < p * (β + 1 / 2) := by nlinarith
    obtain ⟨C₁, hC₁, hstep⟩ := exists_pos_bestWeightedPolyError_favard_step hp hα hβ
    obtain ⟨C₂, hC₂, hih⟩ := ih hα' hβ'
    refine ⟨C₁ * C₂ * 2 ^ r', by positivity, fun {n} hn {f} hf_sob ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hr'n : r' ≤ n - 1 := by omega
    have hf₁ : MemWeightedSobolev (jacobiWeight α β) p 1 f := by
      rw [memWeightedSobolev_one_iff]
      refine ⟨hf_sob.memWeightedLp, ?_, ?_⟩
      · have hle : (1 : WithTop ℕ∞) ≤ ((k + 1 + 1 - 1 : ℕ) : WithTop ℕ∞) := by norm_cast
        exact ContDiffOn.acOnOpenUnitInterval (hf_sob.contDiffOn.of_le hle)
      · simpa [iteratedDeriv_one] using
          hf_sob.memWeightedLp_iteratedDeriv_of_le hp hα hβ le_rfl (by omega : 1 ≤ r' + 1)
    have hf_d : MemWeightedSobolev (jacobiWeight (α + 1 / 2) (β + 1 / 2)) p r' (deriv f) :=
      hf_sob.deriv_jacobiWeight_lp hp hα hβ hr'
    have h1 := hstep hn1 hf₁
    have hw_base : (fun t ↦ jacobiPhi t * jacobiWeight α β t) =ᵐ[
        volume.restrict (Ioc (-1 : ℝ) 1)] jacobiWeight (α + 1 / 2) (β + 1 / 2) := by
      simpa only [pow_one, Nat.cast_one] using ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1
    rw [bestWeightedPolyError_congr_weight_ae hw_base] at h1
    have h2 := hih hr'n hf_d
    rw [← iteratedDeriv_succ' (f := f) (n := k + 1), Nat.sub_sub, add_comm 1 (k + 1),
      bestWeightedPolyError_congr_weight_ae (ae_jacobiPhi_pow_succ_mul_jacobiWeight_Ioc α β r')]
      at h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hnm_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n - 1) := by omega
      exact_mod_cast hnat
    have hpow_le : (n : ℝ) ^ r' ≤ 2 ^ r' * ((n - 1 : ℕ) : ℝ) ^ r' := by
      calc (n : ℝ) ^ r' ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ r' :=
            pow_le_pow_left₀ hn_pos.le hnm_le r'
        _ = 2 ^ r' * ((n - 1 : ℕ) : ℝ) ^ r' := mul_pow _ _ _
    have hinv_le : (((n - 1 : ℕ) : ℝ) ^ r')⁻¹ ≤ 2 ^ r' / (n : ℝ) ^ r' := by
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hn1_pos _) (pow_pos hn_pos _), one_mul]
      exact hpow_le
    have herr_nn : 0 ≤ bestWeightedPolyError
        (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) p (n - (r' + 1))
          (iteratedDeriv (r' + 1) f) :=
      bestWeightedPolyError_nonneg _ _ _ _
    calc bestWeightedPolyError (jacobiWeight α β) p n f
        ≤ C₁ / (n : ℝ) * bestWeightedPolyError
            (jacobiWeight (α + 1 / 2) (β + 1 / 2)) p (n - 1) (deriv f) := h1
      _ ≤ C₁ / (n : ℝ) * (C₂ / ((n - 1 : ℕ) : ℝ) ^ r' * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) p (n - (r' + 1))
              (iteratedDeriv (r' + 1) f)) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hC₁.le hn_pos.le)
      _ = (C₁ / (n : ℝ)) * (C₂ * (((n - 1 : ℕ) : ℝ) ^ r')⁻¹) * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) p (n - (r' + 1))
              (iteratedDeriv (r' + 1) f) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (C₁ / (n : ℝ)) * (C₂ * (2 ^ r' / (n : ℝ) ^ r')) * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) p (n - (r' + 1))
              (iteratedDeriv (r' + 1) f) := by
          gcongr
      _ = (C₁ * C₂ * 2 ^ r') / (n : ℝ) ^ (r' + 1) * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) p (n - (r' + 1))
              (iteratedDeriv (r' + 1) f) := by
          rw [pow_succ]; ring

/-! ### Section 4: Mastroianni--Russo weighted $L^1$ derivative-error inequalities -/

/-- **Mastroianni--Russo first-order weighted $L^1$ derivative-error inequality**: for `-1 < α` and
`-1 < β`, there exist `C₀, C₁ > 0` depending only on `α, β` such that every `m ≥ 1`,
`f ∈ W_1^1(w^{α,β})`, and polynomial `P` of degree `≤ m` satisfy
`‖deriv f - P'‖_{L¹(φ w^{α,β})} ≤ C₀ (m + 1) ‖f - P‖_{L¹(w^{α,β})} +
  C₁ E_{m-1}(deriv f)_{φ w^{α,β}, 1}`. -/
theorem weightedL1Norm_deriv_sub_poly_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 1 f →
      ∀ P : ℝ[X], P.natDegree ≤ m →
        weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ deriv f t - P.derivative.eval t) ≤
          C₀ * ((m : ℝ) + 1) * weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
            C₁ * bestWeightedPolyError
              (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1 (m - 1) (deriv f) := by
  obtain ⟨C_fav, hC_fav, hfav⟩ := exists_pos_simultaneous_favard_of_memWeightedSobolev hα hβ
  obtain ⟨C_B, hC_B, hbern⟩ := weightedL1Norm_jacobiPhi_mul_derivative_le hα hβ
  set C₀ : ℝ := C_B
  set C₁ : ℝ := C_fav + C_B * C_fav
  have hC₀ : 0 < C₀ := hC_B
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₀, C₁, hC₀, hC₁, fun {m} hm {f} hf_sob P hP ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set L : ℝ := weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
    (fun t ↦ deriv f t - P.derivative.eval t)
  set A : ℝ := C₀ * ((m : ℝ) + 1) * weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t)
  rw [← sub_le_iff_le_add', ← inv_mul_le_iff₀ hC₁]
  refine le_bestWeightedPolyError_iff.mpr fun Q hQ ↦ ?_
  rw [inv_mul_le_iff₀ hC₁, sub_le_iff_le_add', weightedLpNorm_one]
  set R : ℝ[X] := polyAntideriv Q
  set h : ℝ → ℝ := fun t ↦ f t - R.eval t
  have hR_deg : R.natDegree ≤ m := (natDegree_polyAntideriv_le Q).trans (by omega)
  have hh_sob : MemWeightedSobolev (jacobiWeight α β) 1 1 h :=
    hf_sob.sub (MemWeightedSobolev.poly hα hβ le_rfl R)
  obtain ⟨S, hS_deg, hS_val, hS_der⟩ := hfav hm hh_sob
  have hf_unpack := (memWeightedSobolev_one_iff _ _ _).mp hf_sob
  rcases hf_unpack with ⟨hf_Lp, hf_AC, hf'_Lp⟩
  have hf_L1 : MemWeightedL1 (jacobiWeight α β) f :=
    (memWeightedL1_iff_memWeightedLp_one _ _).mpr hf_Lp
  have hf'_L1 : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv f) :=
    (memWeightedL1_iff_memWeightedLp_one _ _).mpr hf'_Lp
  have hderiv_ae :
      deriv h =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] fun t ↦ deriv f t - Q.eval t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hf_AC.ae_differentiableAt] with t htd
    have hd : HasDerivAt (fun x ↦ f x - R.eval x) (deriv f t - Q.eval t) t := by
      simpa only [R, derivative_polyAntideriv] using htd.hasDerivAt.fun_sub (R.hasDerivAt t)
    exact hd.deriv
  have hderiv_norm :
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv h) =
        weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
          (fun t ↦ deriv f t - Q.eval t) :=
    weightedL1Norm_congr_ae hderiv_ae
  rw [hderiv_norm] at hS_val hS_der
  set T : ℝ[X] := S + R
  have hT_deg : T.natDegree ≤ m := (natDegree_add_le S R).trans (max_le hS_deg hR_deg)
  have hTP_deg : (T - P).natDegree ≤ m := (natDegree_sub_le T P).trans (max_le hT_deg hP)
  have hT_der : T.derivative = S.derivative + Q := by
    dsimp only [T, R]; rw [derivative_add, derivative_polyAntideriv]
  have hmem_poly : ∀ U : ℝ[X],
      MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (fun t ↦ U.eval t) :=
    fun U ↦ by simpa only [pow_one] using (weightedL1Norm_poly_mem hα hβ U).mul_jacobiPhi_pow 1
  have hmem1 : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t)
      (fun t ↦ deriv h t - S.derivative.eval t) :=
    ((memWeightedL1_iff_memWeightedLp_one _ _).mpr
      ((memWeightedSobolev_one_iff _ _ _).mp hh_sob).2.2).sub (hmem_poly S.derivative)
  have hmem2 : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t)
      (fun t ↦ (T - P).derivative.eval t) :=
    hmem_poly (T - P).derivative
  have hL_ae :
      (fun t ↦ deriv f t - P.derivative.eval t) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
        (fun t ↦ deriv h t - S.derivative.eval t) + fun t ↦ (T - P).derivative.eval t := by
    filter_upwards [hderiv_ae] with t ht
    simp only [Pi.add_apply, derivative_sub, hT_der, eval_sub, eval_add]
    rw [ht]
    ring
  have hL_tri : L ≤
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
        (fun t ↦ deriv h t - S.derivative.eval t) +
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
        (fun t ↦ (T - P).derivative.eval t) := by
    dsimp [L]
    rw [weightedL1Norm_congr_ae hL_ae]
    exact weightedL1Norm_add_le hmem1 hmem2
  have hbern_TP := hbern m (T - P) hTP_deg
  have hfP_mem : MemWeightedL1 (jacobiWeight α β) (fun t ↦ f t - P.eval t) :=
    hf_L1.sub (weightedL1Norm_poly_mem hα hβ P)
  have hhS_mem : MemWeightedL1 (jacobiWeight α β) (fun t ↦ h t - S.eval t) :=
    ((memWeightedL1_iff_memWeightedLp_one _ _).mpr
      ((memWeightedSobolev_one_iff _ _ _).mp hh_sob).1).sub
      (weightedL1Norm_poly_mem hα hβ S)
  have hSh_mem : MemWeightedL1 (jacobiWeight α β) (fun t ↦ S.eval t - h t) := by
    rw [show (fun t ↦ S.eval t - h t) = -(fun t ↦ h t - S.eval t) from by ext t; simp]
    exact hhS_mem.neg
  have hTP_split : (fun t ↦ (T - P).eval t) =
      (fun t ↦ S.eval t - h t) + fun t ↦ f t - P.eval t := by
    ext t
    simp only [T, Pi.add_apply, eval_sub, eval_add, h]
    ring
  have hTP_tri : weightedL1Norm (jacobiWeight α β) (fun t ↦ (T - P).eval t) ≤
      weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - S.eval t) +
        weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) := by
    have hcomm : weightedL1Norm (jacobiWeight α β) (fun t ↦ S.eval t - h t) =
        weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - S.eval t) := by
      simp only [weightedL1Norm_def, ← neg_sub (h _), neg_mul, abs_neg]
    rw [hTP_split, ← hcomm]
    exact weightedL1Norm_add_le hSh_mem hfP_mem
  have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  have hfP_nn : 0 ≤ weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) :=
    weightedL1Norm_nonneg _ _
  calc L ≤ weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
              (fun t ↦ deriv h t - S.derivative.eval t) +
            weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
              (fun t ↦ (T - P).derivative.eval t) := hL_tri
    _ ≤ C_fav * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ deriv f t - Q.eval t) +
          C_B * (m : ℝ) * (weightedL1Norm (jacobiWeight α β) (fun t ↦ h t - S.eval t) +
            weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t)) := by
        gcongr; exact hbern_TP.trans (mul_le_mul_of_nonneg_left hTP_tri (by positivity))
    _ ≤ C_fav * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ deriv f t - Q.eval t) +
          C_B * (m : ℝ) * (C_fav / (m : ℝ) * weightedL1Norm
            (fun t ↦ jacobiPhi t * jacobiWeight α β t) (fun t ↦ deriv f t - Q.eval t) +
            weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t)) := by
        gcongr
    _ = C_B * (m : ℝ) * weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
          C₁ * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ deriv f t - Q.eval t) := by
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        dsimp [C₁]; field_simp [hm_ne]; ring
    _ ≤ A + C₁ * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ deriv f t - Q.eval t) := by
        dsimp [A, C₀]; gcongr

/-- **Mastroianni--Russo order-`r` weighted $L^1$ derivative-error inequality**: for `-1 < α`,
`-1 < β`, and `r ≥ 1`, there exist `C₀, C₁ > 0` depending only on `α, β, r` such that every
`m ≥ r`, `f ∈ W_r^1(w^{α,β})`, and polynomial `P` of degree `≤ m` satisfy
`‖f^{(r)} - P^{(r)}‖_{L¹(φ^r w^{α,β})} ≤ C₀ (m + 1)^r ‖f - P‖_{L¹(w^{α,β})} +
  C₁ E_{m-r}(f^{(r)})_{φ^r w^{α,β}, 1}`. -/
theorem weightedL1Norm_iteratedDeriv_sub_poly_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {m : ℕ}, r ≤ m → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 r f →
      ∀ P : ℝ[X], P.natDegree ≤ m →
        weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
            (fun t ↦ iteratedDeriv r f t - (Polynomial.derivative^[r] P).eval t) ≤
          C₀ * ((m : ℝ) + 1) ^ r * weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
            C₁ * bestWeightedPolyError
              (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1 (m - r) (iteratedDeriv r f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k generalizing α β with
  | zero =>
    obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ := weightedL1Norm_deriv_sub_poly_le hα hβ
    refine ⟨C₀, C₁, hC₀, hC₁, fun {m} hm {f} hf_sob P hP ↦ ?_⟩
    simpa [pow_one, iteratedDeriv_one] using hbd hm hf_sob P hP
  | succ k ih =>
    set r' : ℕ := k + 1
    have hr' : 1 ≤ r' := Nat.succ_le_succ (Nat.zero_le _)
    have hα' : -1 < α + 1 / 2 := by linarith
    have hβ' : -1 < β + 1 / 2 := by linarith
    obtain ⟨C₀_ih, C₁_ih, hC₀_ih, hC₁_ih, hih⟩ := ih hα' hβ'
    obtain ⟨C₀_1, C₁_1, hC₀_1, hC₁_1, h1⟩ := weightedL1Norm_deriv_sub_poly_le hα hβ
    obtain ⟨C_fav, hC_fav, hfav⟩ := exists_pos_bestWeightedPolyError_favard_iterated
      (α := α + 1 / 2) (β := β + 1 / 2) (p := 1) le_rfl (by linarith) (by linarith) r' hr'
    set C₀ : ℝ := C₀_ih * C₀_1
    set C₁ : ℝ := C₁_ih + C₀_ih * C₁_1 * C_fav * 2 ^ r'
    refine ⟨C₀, C₁, mul_pos hC₀_ih hC₀_1, by positivity, fun {m} hm {f} hf_sob P hP ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    have hr'm : r' ≤ m - 1 := by omega
    have hf₁ : MemWeightedSobolev (jacobiWeight α β) 1 1 f := by
      rw [memWeightedSobolev_one_iff]
      refine ⟨hf_sob.memWeightedLp, ?_, ?_⟩
      · have hle : (1 : WithTop ℕ∞) ≤ ((k + 1 + 1 - 1 : ℕ) : WithTop ℕ∞) := by norm_cast
        exact ContDiffOn.acOnOpenUnitInterval (hf_sob.contDiffOn.of_le hle)
      · simpa [iteratedDeriv_one] using
          (hf_sob.memWeightedL1_iteratedDeriv_of_le hα hβ le_rfl
            (by omega : 1 ≤ r' + 1)).memWeightedLp_one
    have hf_d : MemWeightedSobolev (jacobiWeight (α + 1 / 2) (β + 1 / 2)) 1 r' (deriv f) :=
      hf_sob.deriv_jacobiWeight hα hβ hr'
    have hP'_deg : P.derivative.natDegree ≤ m - 1 :=
      (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
    have h_ih_bd := hih hr'm hf_d P.derivative hP'_deg
    have hw_base : (fun t ↦ jacobiPhi t * jacobiWeight α β t) =ᵐ[
        volume.restrict (Ioc (-1 : ℝ) 1)] jacobiWeight (α + 1 / 2) (β + 1 / 2) := by
      simpa only [pow_one, Nat.cast_one] using ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1
    have hiter : (Polynomial.derivative^[r'] P.derivative) =
        Polynomial.derivative^[r' + 1] P :=
      (Function.iterate_succ_apply (⇑Polynomial.derivative) r' P).symm
    rw [← iteratedDeriv_succ' (f := f) (n := r'), hiter, Nat.sub_sub, add_comm 1 r',
      weightedL1Norm_congr_weight_ae (ae_jacobiPhi_pow_succ_mul_jacobiWeight_Ioc α β r'),
      bestWeightedPolyError_congr_weight_ae (ae_jacobiPhi_pow_succ_mul_jacobiWeight_Ioc α β r'),
      ← weightedL1Norm_congr_weight_ae hw_base] at h_ih_bd
    have hm_sub_add : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
      exact_mod_cast this
    rw [hm_sub_add] at h_ih_bd
    have h_1_bd := h1 hm1 hf₁ P hP
    have h_fav_bd := hfav hr'm hf_d
    rw [← iteratedDeriv_succ' (f := f) (n := r'), Nat.sub_sub, add_comm 1 r',
      ← bestWeightedPolyError_congr_weight_ae hw_base,
      bestWeightedPolyError_congr_weight_ae (ae_jacobiPhi_pow_succ_mul_jacobiWeight_Ioc α β r')]
      at h_fav_bd
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have hmm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
      have hnat : m ≤ 2 * (m - 1) := by omega
      exact_mod_cast hnat
    have hpow_ratio : (m : ℝ) ^ r' / ((m - 1 : ℕ) : ℝ) ^ r' ≤ 2 ^ r' := by
      rw [div_le_iff₀ (pow_pos hm1_pos _)]
      calc (m : ℝ) ^ r' ≤ (2 * ((m - 1 : ℕ) : ℝ)) ^ r' :=
            pow_le_pow_left₀ hm_pos.le hmm_le r'
        _ = 2 ^ r' * ((m - 1 : ℕ) : ℝ) ^ r' := mul_pow _ _ _
    have hm_add_pow : (m : ℝ) ^ r' ≤ ((m : ℝ) + 1) ^ r' :=
      pow_le_pow_left₀ hm_pos.le (le_add_of_nonneg_right zero_le_one) r'
    have hfP_nn : 0 ≤ weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) :=
      weightedL1Norm_nonneg _ _
    have herr_nn : 0 ≤ bestWeightedPolyError
        (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
          (iteratedDeriv (r' + 1) f) :=
      bestWeightedPolyError_nonneg _ _ _ _
    calc weightedL1Norm (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t)
            (fun t ↦ iteratedDeriv (r' + 1) f t - (Polynomial.derivative^[r' + 1] P).eval t)
        ≤ C₀_ih * (m : ℝ) ^ r' *
            weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
              (fun t ↦ deriv f t - P.derivative.eval t) +
          C₁_ih * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
              (iteratedDeriv (r' + 1) f) := h_ih_bd
      _ ≤ C₀_ih * (m : ℝ) ^ r' *
            (C₀_1 * ((m : ℝ) + 1) *
              weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
              C₁_1 * bestWeightedPolyError
                (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1 (m - 1) (deriv f)) +
          C₁_ih * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
              (iteratedDeriv (r' + 1) f) := by gcongr
      _ ≤ C₀_ih * (m : ℝ) ^ r' *
            (C₀_1 * ((m : ℝ) + 1) *
              weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
              C₁_1 * (C_fav / ((m - 1 : ℕ) : ℝ) ^ r' * bestWeightedPolyError
                (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
                  (iteratedDeriv (r' + 1) f))) +
          C₁_ih * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
              (iteratedDeriv (r' + 1) f) := by gcongr
      _ = (C₀_ih * C₀_1) * ((m : ℝ) ^ r' * ((m : ℝ) + 1)) *
            weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
          (C₁_ih + C₀_ih * C₁_1 * C_fav * ((m : ℝ) ^ r' / ((m - 1 : ℕ) : ℝ) ^ r')) *
            bestWeightedPolyError
              (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
                (iteratedDeriv (r' + 1) f) := by ring
      _ ≤ (C₀_ih * C₀_1) * (((m : ℝ) + 1) ^ r' * ((m : ℝ) + 1)) *
            weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
          (C₁_ih + C₀_ih * C₁_1 * C_fav * 2 ^ r') *
            bestWeightedPolyError
              (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
                (iteratedDeriv (r' + 1) f) := by gcongr
      _ = C₀ * ((m : ℝ) + 1) ^ (r' + 1) *
            weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
          C₁ * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ (r' + 1) * jacobiWeight α β t) 1 (m - (r' + 1))
              (iteratedDeriv (r' + 1) f) := by
          dsimp only [C₀, C₁]; rw [← pow_succ]

/-! ### Section 5: Non-degenerate concrete witness -/

private lemma integral_sq_sub_linear_signed (c₀ c₁ : ℝ) :
    (∫ t in (-1 : ℝ)..(-1 / 2), (t ^ 2 - (c₀ + c₁ * t))) -
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), (t ^ 2 - (c₀ + c₁ * t))) +
      (∫ t in (1 / 2 : ℝ)..1, (t ^ 2 - (c₀ + c₁ * t))) = 1 / 2 := by
  have hi : ∀ a b : ℝ,
      ∫ t in a..b, (t ^ 2 - (c₀ + c₁ * t)) =
        (b ^ 3 - a ^ 3) / 3 - c₀ * (b - a) - c₁ * ((b ^ 2 - a ^ 2) / 2) := fun a b ↦ by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume a b :=
      (continuous_pow 2).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t) volume a b :=
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable a b
    have hadd : ∫ t in a..b, (c₀ + c₁ * t) =
        (∫ _ in a..b, c₀) + ∫ t in a..b, c₁ * t :=
      intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable a b)
    rw [intervalIntegral.integral_sub h1 h2, hadd, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    ring
  rw [hi (-1) (-1 / 2), hi (-1 / 2) (1 / 2), hi (1 / 2) 1]
  ring

private lemma integral_neg_one_one_two_mul_abs_mul_jacobiPhi :
    ∫ t in (-1 : ℝ)..1, |2 * t| * jacobiPhi t = 4 / 3 := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun t ↦ |2 * t| * jacobiPhi t) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
  simp only [Real.cos_zero, Real.cos_pi, Function.comp_apply, smul_eq_mul, neg_mul] at hsub
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have htrig : ∫ t in (-1 : ℝ)..1, |2 * t| * jacobiPhi t =
      2 * ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * Real.sin θ ^ 2 := by
    have h := (neg_inj.mp hsub).symm
    rw [h, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
    rw [jacobiPhi_cos, abs_of_nonneg hsn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hcont : Continuous (fun θ : ℝ ↦ |Real.cos θ| * Real.sin θ ^ 2) :=
    Real.continuous_cos.abs.mul (Real.continuous_sin.pow 2)
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * Real.sin θ ^ 2 = 1 / 3 := by
    have heq : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * Real.sin θ ^ 2 =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
      rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)]
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x ↦ Real.sin x ^ 3 / 3) (Real.cos θ * Real.sin θ ^ 2) θ :=
      fun θ _ ↦ by
        simpa using (((Real.hasDerivAt_sin θ).pow 3).div_const 3).congr_deriv (by ring)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _)]
    simp [Real.sin_pi_div_two, Real.sin_zero]
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * Real.sin θ ^ 2 = 1 / 3 := by
    have heq : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * Real.sin θ ^ 2 =
        ∫ θ in (Real.pi / 2)..Real.pi, -(Real.cos θ * Real.sin θ ^ 2) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      rw [abs_of_nonpos
        (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1.le (by linarith [Real.pi_pos, hθ.2])),
        neg_mul]
    have hd : ∀ θ ∈ uIcc (Real.pi / 2) Real.pi,
        HasDerivAt (fun x ↦ -(Real.sin x ^ 3 / 3)) (-(Real.cos θ * Real.sin θ ^ 2)) θ :=
      fun θ _ ↦ by
        simpa using ((((Real.hasDerivAt_sin θ).pow 3).div_const 3).fun_neg).congr_deriv (by ring)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul (Real.continuous_sin.pow 2)).neg.intervalIntegrable _ _)]
    simp [Real.sin_pi, Real.sin_pi_div_two]
  rw [htrig, ← hsp, h1, h2]
  norm_num

/-- Non-degenerate concrete witness for the weighted $L^1$ Favard inequalities at `α = 0`,
`β = 0`, `p = 1`, `n = 1`, `f(t) = t^2`: `f ∈ W_1^1(w^{0,0})`, `E_1(f)_{w^{0,0}, 1} = 1 / 2 > 0`,
and `E_0(f')_{φ w^{0,0}, 1} = 4 / 3 > 0`. -/
theorem bestWeightedPolyError_favard_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    MemWeightedSobolev (jacobiWeight 0 0) 1 1 f ∧
      bestWeightedPolyError (jacobiWeight 0 0) 1 1 f = 1 / 2 ∧
      bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1 0 (deriv f) = 4 / 3 ∧
      0 < bestWeightedPolyError (jacobiWeight 0 0) 1 1 f ∧
      0 < bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1 0 (deriv f) := by
  intro f
  have hf_sob : MemWeightedSobolev (jacobiWeight 0 0) 1 1 f :=
    MemWeightedSobolev.contDiff_mem (by norm_num) (by norm_num) le_rfl (contDiff_id.pow 2)
  have hw0 : ∀ t : ℝ, jacobiWeight 0 0 t = 1 := fun t ↦ by simp [jacobiWeight_def]
  have hf_err : bestWeightedPolyError (jacobiWeight 0 0) 1 1 f = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have hle := bestWeightedPolyError_le_weightedLpNorm_sub (w := jacobiWeight 0 0) (p := 1)
        (n := 1) (f := f) (P := Polynomial.C (1 / 4 : ℝ)) (by simp)
      have hnorm : weightedL1Norm (jacobiWeight 0 0)
          (fun t ↦ f t - (Polynomial.C (1 / 4 : ℝ)).eval t) = 1 / 2 := by
        rw [weightedL1Norm_def]
        have heq' : ∫ t in (-1 : ℝ)..1, |(f t - (Polynomial.C (1 / 4 : ℝ)).eval t) *
            jacobiWeight 0 0 t| = ∫ t in (-1 : ℝ)..1, |t ^ 2 - 1 / 4| :=
          intervalIntegral.integral_congr fun t _ ↦ by simp [f, hw0]
        rw [heq']
        have hcont : Continuous (fun t : ℝ ↦ |t ^ 2 - 1 / 4|) :=
          ((continuous_pow 2).sub continuous_const).abs
        have hsp : ∫ t in (-1 : ℝ)..1, |t ^ 2 - 1 / 4| =
            (∫ t in (-1 : ℝ)..(-1 / 2), |t ^ 2 - 1 / 4|) +
              (∫ t in (-1 / 2 : ℝ)..(1 / 2), |t ^ 2 - 1 / 4|) +
              ∫ t in (1 / 2 : ℝ)..1, |t ^ 2 - 1 / 4| := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (-1) (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable (-1) (-1 / 2)) (hcont.intervalIntegrable (-1 / 2) (1 / 2))]
        have hL : ∫ t in (-1 : ℝ)..(-1 / 2), |t ^ 2 - 1 / 4| =
            ∫ t in (-1 : ℝ)..(-1 / 2), (t ^ 2 - (1 / 4 + 0 * t)) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
          rw [uIoc_of_le (by norm_num)] at ht
          rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]; ring
        have hM : ∫ t in (-1 / 2 : ℝ)..(1 / 2), |t ^ 2 - 1 / 4| =
            -∫ t in (-1 / 2 : ℝ)..(1 / 2), (t ^ 2 - (1 / 4 + 0 * t)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
          rw [uIoc_of_le (by norm_num)] at ht
          rw [abs_of_nonpos (by nlinarith [ht.1, ht.2])]; ring
        have hR : ∫ t in (1 / 2 : ℝ)..1, |t ^ 2 - 1 / 4| =
            ∫ t in (1 / 2 : ℝ)..1, (t ^ 2 - (1 / 4 + 0 * t)) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
          rw [uIoc_of_le (by norm_num)] at ht
          rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]; ring
        rw [hsp, hL, hM, hR]
        simpa [sub_eq_add_neg] using integral_sq_sub_linear_signed (1 / 4) 0
      rw [weightedLpNorm_one] at hle
      exact hle.trans_eq hnorm
    · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
      rw [weightedLpNorm_one, weightedL1Norm_def]
      have hP_eq : ∀ t : ℝ, P.eval t = P.coeff 0 + P.coeff 1 * t := fun t ↦ by
        have hsum := congrArg (eval t) (P.as_sum_range' 2 (by omega))
        simpa [Finset.sum_range_succ, eval_add, eval_monomial, pow_zero, pow_one, mul_one] using
          hsum
      have heq : ∫ t in (-1 : ℝ)..1, |(f t - P.eval t) * jacobiWeight 0 0 t| =
          ∫ t in (-1 : ℝ)..1, |t ^ 2 - (P.coeff 0 + P.coeff 1 * t)| :=
        intervalIntegral.integral_congr fun t _ ↦ by simp [f, hw0, hP_eq t]
      rw [heq]
      have hcont_abs : Continuous (fun t : ℝ ↦ |t ^ 2 - (P.coeff 0 + P.coeff 1 * t)|) :=
        ((continuous_pow 2).sub (continuous_const.add (continuous_const.mul continuous_id))).abs
      have hcont_lin : Continuous (fun t : ℝ ↦ t ^ 2 - (P.coeff 0 + P.coeff 1 * t)) :=
        (continuous_pow 2).sub (continuous_const.add (continuous_const.mul continuous_id))
      have hsp : ∫ t in (-1 : ℝ)..1, |t ^ 2 - (P.coeff 0 + P.coeff 1 * t)| =
          (∫ t in (-1 : ℝ)..(-1 / 2), |t ^ 2 - (P.coeff 0 + P.coeff 1 * t)|) +
            (∫ t in (-1 / 2 : ℝ)..(1 / 2), |t ^ 2 - (P.coeff 0 + P.coeff 1 * t)|) +
            ∫ t in (1 / 2 : ℝ)..1, |t ^ 2 - (P.coeff 0 + P.coeff 1 * t)| := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_abs.intervalIntegrable (-1) (1 / 2)) (hcont_abs.intervalIntegrable (1 / 2) 1),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hcont_abs.intervalIntegrable (-1) (-1 / 2))
            (hcont_abs.intervalIntegrable (-1 / 2) (1 / 2))]
      have hL := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ -1 / 2)
        (hcont_lin.intervalIntegrable (μ := volume) _ _)
        (hcont_abs.intervalIntegrable (μ := volume) _ _) fun t _ ↦ le_abs_self _
      have hM := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
        ((continuous_neg.comp hcont_lin).intervalIntegrable (μ := volume) _ _)
        (hcont_abs.intervalIntegrable (μ := volume) _ _) fun t _ ↦ neg_le_abs _
      have hR := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (hcont_lin.intervalIntegrable (μ := volume) _ _)
        (hcont_abs.intervalIntegrable (μ := volume) _ _) fun t _ ↦ le_abs_self _
      dsimp only [Function.comp_apply] at hM
      rw [intervalIntegral.integral_neg] at hM
      have hsum := integral_sq_sub_linear_signed (P.coeff 0) (P.coeff 1)
      linarith
  have hf_deriv : deriv f = fun t : ℝ ↦ 2 * t := by
    ext t; rw [(hasDerivAt_pow 2 t).deriv]; norm_num
  have hf'_err :
      bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1 0 (deriv f) = 4 / 3 := by
    rw [hf_deriv]
    refine le_antisymm ?_ ?_
    · have hle := bestWeightedPolyError_le_weightedLpNorm
        (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1 0 (fun t : ℝ ↦ 2 * t)
      rw [weightedLpNorm_one, weightedL1Norm_def] at hle
      have heq : ∫ t in (-1 : ℝ)..1, |2 * t * (jacobiPhi t * jacobiWeight 0 0 t)| =
          ∫ t in (-1 : ℝ)..1, |2 * t| * jacobiPhi t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [hw0 t, mul_one, abs_mul, abs_of_nonneg (jacobiPhi_nonneg t)]
      rw [heq, integral_neg_one_one_two_mul_abs_mul_jacobiPhi] at hle
      exact hle
    · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
      rw [weightedLpNorm_one, weightedL1Norm_def]
      have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP
      set c : ℝ := P.coeff 0
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ |2 * t - c| * jacobiPhi t) volume (-1) 1 :=
        (((continuous_const.mul continuous_id).sub continuous_const).abs.mul
          continuous_jacobiPhi).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ |2 * t + c| * jacobiPhi t) volume (-1) 1 :=
        (((continuous_const.mul continuous_id).add continuous_const).abs.mul
          continuous_jacobiPhi).intervalIntegrable _ _
      have hsym : ∫ t in (-1 : ℝ)..1, |2 * t + c| * jacobiPhi t =
          ∫ t in (-1 : ℝ)..1, |2 * t - c| * jacobiPhi t := by
        have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (fun t ↦ |2 * t - c| * jacobiPhi t)
        simp only [neg_neg] at hc
        have heq : (fun t : ℝ ↦ |2 * -t - c| * jacobiPhi (-t)) =
            fun t : ℝ ↦ |2 * t + c| * jacobiPhi t := by
          ext t; rw [jacobiPhi_neg, show 2 * -t - c = -(2 * t + c) by ring, abs_neg]
        rw [heq] at hc
        exact hc
      have hmono : ∫ t in (-1 : ℝ)..1, 2 * (|2 * t| * jacobiPhi t) ≤
          ∫ t in (-1 : ℝ)..1, (|2 * t - c| * jacobiPhi t + |2 * t + c| * jacobiPhi t) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((continuous_const.mul continuous_id).abs.mul continuous_jacobiPhi).const_mul 2
            |>.intervalIntegrable _ _) (hint1.add hint2) fun t _ ↦ ?_
        have htri : 2 * |2 * t| ≤ |2 * t - c| + |2 * t + c| := by
          calc 2 * |2 * t| = |(2 * t - c) + (2 * t + c)| := by
                rw [show (2 * t - c) + (2 * t + c) = (2 : ℝ) * (2 * t) by ring,
                  abs_mul (2 : ℝ) (2 * t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ |2 * t - c| + |2 * t + c| := abs_add_le _ _
        calc 2 * (|2 * t| * jacobiPhi t) = (2 * |2 * t|) * jacobiPhi t := by ring
          _ ≤ (|2 * t - c| + |2 * t + c|) * jacobiPhi t :=
              mul_le_mul_of_nonneg_right htri (jacobiPhi_nonneg t)
          _ = |2 * t - c| * jacobiPhi t + |2 * t + c| * jacobiPhi t := by ring
      rw [intervalIntegral.integral_const_mul, integral_neg_one_one_two_mul_abs_mul_jacobiPhi,
        intervalIntegral.integral_add hint1 hint2, hsym] at hmono
      have hnorm_eq :
          ∫ t in (-1 : ℝ)..1, |(2 * t - P.eval t) * (jacobiPhi t * jacobiWeight 0 0 t)| =
            ∫ t in (-1 : ℝ)..1, |2 * t - c| * jacobiPhi t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [hP_eq, eval_C, hw0 t, mul_one, abs_mul, abs_of_nonneg (jacobiPhi_nonneg t)]
      rw [hnorm_eq]
      linarith
  exact ⟨hf_sob, hf_err, hf'_err, by linarith, by linarith⟩

end Polynomial
end
