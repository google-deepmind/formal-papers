module

public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
public import PaperLib.Probability.RandomMatrix.WishartInverseTrace
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.InverseGamma.Basic
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
import TauCeti.Probability.Distributions.Wishart.LowDimension

/-!
# Smallest-Eigenvalue Tails and Inverse Moments of Standard Wishart Matrices

Under standard Lean axioms, smallest-eigenvalue lower-tail bounds and sharp inverse
smallest-eigenvalue moment bounds
for standard real nonsingular Wishart matrices
(`TauCeti.Probability.nonsingularWishartMeasure (k + p) 1`), building on
`PaperLib.Probability.RandomMatrix.WishartHouseholderChart` and
`PaperLib.Probability.RandomMatrix.WishartInverseTrace`.

## Main declarations

* `TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow` and
  `TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure`: Chen–Dongarra
  smallest-eigenvalue lower-tail bounds for all $k \ge 1$, $p : \mathbb{N}$.
* `TauCeti.Probability.integrable_inv_minEigenvalue_nonsingularWishartMeasure` and
  `TauCeti.Probability.integral_inv_minEigenvalue_nonsingularWishartMeasure_le`: AM–GM + Stirling
  upper bound on $\mathbb{E}[\lambda_{\min}(W)^{-1}]$ for all $k \ge 1$, $p \ge 2$.
* `TauCeti.Probability.integral_inv_minEigenvalue_nonsingularWishartMeasure_le_damped`:
  AM–GM + $\chi^2_{p+3}$ MGF damped upper bound with factor $17 / 20$ for $k > 2 p$ and $p \ge 30$.
* `TauCeti.Probability.integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal`:
  universal upper bound $\mathbb{E}[\lambda_{\min}(W)^{-1}] \le (17 / 20) e^2 (k + p) / p^2$
  for all $k \ge 1$, $p \ge 2$.
* `TauCeti.Probability.wishartSpectralTail_witness_finOne`: non-vacuity witness at $k = 1$.

## References

* Maya Ramchandran, Rajarshi Mukherjee, *On Ensembling vs Merging: Least Squares and Random
  Forests under Covariate Shift*, arXiv:2106.02589 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

private abbrev Sym (k : ℕ) := selfAdjoint.submodule ℝ (Mat k)

/-! ### Part 2: Chen–Dongarra smallest-eigenvalue tail and inverse-eigenvalue moments -/

section MinEigenvalueTail

/-- Spectral determinant-to-exponential-trace inequality: for symmetric positive-definite `B`
with `B - lam • 1` positive definite,
`det (B - lam • 1) / det B ≤ exp (-lam * tr (B⁻¹))`. -/
private lemma det_sub_smul_div_det_le_exp_neg_trace_inv {m : ℕ} {lam : ℝ}
    {B : Sym m} (hB : (B : Mat m).PosDef) (hBlam : ((B : Mat m) - lam • 1).PosDef) :
    ((B : Mat m) - lam • 1).det / (B : Mat m).det ≤ Real.exp (-lam * (B : Mat m)⁻¹.trace) := by
  let hH := selfAdjoint.isHermitian_coe B
  let U : Mat m := (hH.eigenvectorUnitary : Mat m)
  let β : Fin m → ℝ := hH.eigenvalues
  have hU_mem := Unitary.mem_iff.mp hH.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa [U, star_eq_conjTranspose] using hU_mem.2
  have hUU' : Uᴴ * U = 1 := by simpa [U, star_eq_conjTranspose] using hU_mem.1
  have hspec : (B : Mat m) = U * Matrix.diagonal β * Uᴴ := by
    simpa [U, β, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      star_eq_conjTranspose] using hH.spectral_theorem
  have hBsub : (B : Mat m) - lam • 1 = U * Matrix.diagonal (fun i ↦ β i - lam) * Uᴴ := by
    have h1 : lam • (1 : Mat m) = U * Matrix.diagonal (fun _ ↦ lam) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hβ_pos : ∀ i, 0 < β i := hB.eigenvalues_pos
  have hβ_gt : ∀ i, lam < β i := fun i ↦ by
    let v : Fin m → ℝ := ⇑(hH.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      rw [show dotProduct v v = ∑ j, (hH.eigenvectorBasis i j) ^ 2 by simp [dotProduct, sq, v],
        ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv1; norm_num at hv1
    have hpos := hBlam.dotProduct_mulVec_pos hv0
    have hBv : dotProduct v ((B : Mat m) *ᵥ v) = β i := by
      simpa [β, v] using (hH.eigenvalues_eq i).symm
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hBv, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hv1, smul_eq_mul, mul_one] at hpos
    linarith
  have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hdet_B : (B : Mat m).det = ∏ i, β i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, β i) * hdetU
  have hdet_sub : ((B : Mat m) - lam • 1).det = ∏ i, (β i - lam) := by
    rw [hBsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, (β i - lam)) * hdetU
  have hinv_eq : (B : Mat m)⁻¹ = U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (B : Mat m) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ)
        = U * Matrix.diagonal β * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal β * Matrix.diagonal (fun i ↦ (β i)⁻¹)) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ β i * (β i)⁻¹) = fun _ ↦ (1 : ℝ) from
              funext fun i ↦ mul_inv_cancel₀ (hβ_pos i).ne', Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have htr_inv : (B : Mat m)⁻¹.trace = ∑ i, (β i)⁻¹ := by
    rw [hinv_eq, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
  rw [hdet_sub, hdet_B, htr_inv, ← Finset.prod_div_distrib, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (sub_nonneg.mpr (hβ_gt i).le) (hβ_pos i).le)
    fun i _ ↦ ?_
  rw [sub_div, div_self (hβ_pos i).ne', show 1 - lam / β i = (-lam * (β i)⁻¹) + 1 by ring]
  exact Real.add_one_le_exp _

/-- Rising factorial identity `Γ(a + r) / Γ(a) = ∏_{j < r} (a + j)` for `a > 0`. -/
private lemma gamma_add_nat_div {a : ℝ} (ha : 0 < a) (r : ℕ) :
    Real.Gamma (a + r) / Real.Gamma a = ∏ j ∈ Finset.range r, (a + j) := by
  induction r with
  | zero => simp [(Real.Gamma_pos_of_pos ha).ne']
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity)]; ring

/-- Log-convexity half-step bound `Γ(a + 1/2) ≤ √a * Γ(a)` for `a > 0`. -/
private lemma gamma_add_half_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ≤ Real.sqrt a * Real.Gamma a := by
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < a + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (a + 1) = a + 1 / 2 by simp only [smul_eq_mul]; ring]
    at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * Real.log (Real.Gamma a) + (1 / 2 : ℝ) * Real.log (Real.Gamma (a + 1)) =
      Real.log (Real.sqrt a * Real.Gamma a) by
    rw [Real.Gamma_add_one ha.ne', Real.log_mul ha.ne' hGa.ne',
      Real.log_mul (Real.sqrt_pos.mpr ha).ne' hGa.ne', Real.log_sqrt ha.le]; ring] at hconv
  have hexp := Real.exp_le_exp.mpr hconv
  rwa [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
    Real.exp_log (mul_pos (Real.sqrt_pos.mpr ha) hGa)] at hexp

/-- AM–GM and log-convexity Gamma ratio bound: for all `k ≥ 1` and `p : ℕ`,
`Γ((k + p + 1) / 2) / Γ(k / 2) ≤ ((2 k + p) / 4) ^ ((p + 1) / 2)`. -/
private lemma gamma_ratio_le_rpow {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    Real.Gamma (((k : ℝ) + p + 1) / 2) / Real.Gamma ((k : ℝ) / 2) ≤
      ((2 * (k : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  rcases Nat.even_or_odd (p + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr1 : 1 ≤ r := by omega
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hp_eq : (p : ℝ) + 1 = 2 * (r : ℝ) := by exact_mod_cast (show p + 1 = 2 * r by omega)
    rw [show ((k : ℝ) + p + 1) / 2 = (k : ℝ) / 2 + (r : ℝ) by linarith,
      show ((p : ℝ) + 1) / 2 = (r : ℝ) by linarith, gamma_add_nat_div ha r]
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range r)
      (fun _ ↦ (r : ℝ)⁻¹) (fun j ↦ (k : ℝ) / 2 + (j : ℝ))
      (fun _ _ ↦ by positivity) (by simp [hrpos.ne']) (fun _ _ ↦ by positivity)
    have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) ham hrpos.le
    rw [← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)] at hpow
    have hprod : ∏ j ∈ Finset.range r, (((k : ℝ) / 2 + (j : ℝ)) ^ (r : ℝ)⁻¹) ^ (r : ℝ) =
        ∏ j ∈ Finset.range r, ((k : ℝ) / 2 + (j : ℝ)) :=
      Finset.prod_congr rfl fun _ _ ↦ by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hrpos.ne', Real.rpow_one]
    have hsum : ∑ j ∈ Finset.range r, (r : ℝ)⁻¹ * ((k : ℝ) / 2 + (j : ℝ)) ≤
        (2 * (k : ℝ) + p) / 4 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, show (∑ i ∈ Finset.range r, (i : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) / 2 by
          have h2 := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two r)
          push_cast [Nat.cast_sub hr1] at h2; linarith,
        show (r : ℝ)⁻¹ * ((r : ℝ) * ((k : ℝ) / 2) + (r : ℝ) * ((r : ℝ) - 1) / 2) =
          (2 * (k : ℝ) + 2 * (r : ℝ) - 2) / 4 by field_simp [hrpos.ne']; ring]; linarith
    rw [hprod] at hpow
    exact hpow.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum hrpos.le)
  · have hp_eq : (p : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (show p = 2 * r by omega)
    rw [show ((k : ℝ) + p + 1) / 2 = ((k : ℝ) / 2 + (r : ℝ)) + 1 / 2 by linarith,
      show ((p : ℝ) + 1) / 2 = (2 * (r : ℝ) + 1) / 2 by linarith]
    have hstep : Real.Gamma ((k : ℝ) / 2 + r + 1 / 2) / Real.Gamma ((k : ℝ) / 2) ≤
        Real.sqrt ((k : ℝ) / 2 + r) * ∏ j ∈ Finset.range r, ((k : ℝ) / 2 + j) := by
      calc _ ≤ (Real.sqrt ((k : ℝ) / 2 + r) * Real.Gamma ((k : ℝ) / 2 + r)) /
              Real.Gamma ((k : ℝ) / 2) :=
            div_le_div_of_nonneg_right (gamma_add_half_le (by positivity))
              (Real.Gamma_pos_of_pos ha).le
        _ = Real.sqrt ((k : ℝ) / 2 + r) * ∏ j ∈ Finset.range r, ((k : ℝ) / 2 + j) := by
            rw [← gamma_add_nat_div ha r]; ring
    refine hstep.trans ?_
    set N : ℝ := 2 * (r : ℝ) + 1; have hN : 0 < N := by positivity
    let w : ℕ → ℝ := fun j ↦ if j = r then N⁻¹ else 2 / N
    have hw_nn : ∀ j ∈ Finset.range (r + 1), 0 ≤ w j := fun j _ ↦ by
      simp only [w]; split_ifs <;> positivity
    have hw_sum : ∑ j ∈ Finset.range (r + 1), w j = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j hj ↦
          ite_eq_right (Finset.mem_range.mp hj).ne, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, show w r = N⁻¹ from ite_eq_left rfl]
      field_simp [hN.ne']; simp only [N]; ring
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range (r + 1)) w
      (fun j ↦ (k : ℝ) / 2 + (j : ℝ)) hw_nn hw_sum (fun _ _ ↦ by positivity)
    have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) ham
      (show (0 : ℝ) ≤ N / 2 by positivity)
    rw [← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity), Finset.prod_range_succ,
      Finset.prod_congr rfl fun j hj ↦ by
        rw [show w j = 2 / N from ite_eq_right (Finset.mem_range.mp hj).ne,
          ← Real.rpow_mul (by positivity), show 2 / N * (N / 2) = 1 by field_simp [hN.ne'],
          Real.rpow_one],
      show (((k : ℝ) / 2 + (r : ℝ)) ^ w r) ^ (N / 2) = Real.sqrt ((k : ℝ) / 2 + r) by
        rw [show w r = N⁻¹ from ite_eq_left rfl, ← Real.rpow_mul (by positivity),
          show N⁻¹ * (N / 2) = 1 / 2 by field_simp [hN.ne'], Real.sqrt_eq_rpow], mul_comm] at hpow
    refine hpow.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hw_nn j hj) (by positivity)) ?_ (by positivity))
    rw [Finset.sum_range_succ, show ∑ j ∈ Finset.range r, w j * ((k : ℝ) / 2 + (j : ℝ)) =
        (2 / N) * ((r : ℝ) * ((k : ℝ) / 2) + (r : ℝ) * ((r : ℝ) - 1) / 2) by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [show w j = 2 / N from
            ite_eq_right (Finset.mem_range.mp hj).ne], ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 2; rcases r with _ | r'
      · simp
      · have h2 := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (r' + 1))
        push_cast [Nat.cast_sub (Nat.succ_pos r')] at h2 ⊢; linarith,
      show w r = N⁻¹ from ite_eq_left rfl,
      show (2 / N) * ((r : ℝ) * ((k : ℝ) / 2) + (r : ℝ) * ((r : ℝ) - 1) / 2) +
          N⁻¹ * ((k : ℝ) / 2 + (r : ℝ)) = (k : ℝ) / 2 + (r : ℝ) ^ 2 / N by
        field_simp [hN.ne']; simp only [N]; ring,
      show (2 * (k : ℝ) + p) / 4 = (k : ℝ) / 2 + (r : ℝ) / 2 by linarith]
    have hfrac : (r : ℝ) ^ 2 / N ≤ (r : ℝ) / 2 := by
      rw [div_le_div_iff₀ hN two_pos]; simp only [N]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith

/-- Elementary Lebesgue integral `∫⁻ λ ∈ (0, L), λ ^ (α - 1) dλ = L ^ α / α` for `L > 0, α > 0`. -/
private lemma lintegral_Ioo_rpow_eq {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ∫⁻ lam in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (lam ^ (α - 1)) =
      ENNReal.ofReal (L ^ α / α) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Set.Ioc 0 L) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 L)] fun x : ℝ ↦ x ^ (α - 1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hL.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : α - 1 + 1 ≠ 0),
    sub_zero, show α - 1 + 1 = α by ring]

/-- Sharp Stirling upper bound on the Wishart smallest-eigenvalue lower-tail prefactor
`A_{k,p} = 2 ^ ((p + 1) / 2) * Γ((k + p + 1) / 2) / (Γ(k / 2) * (p + 1)!)`. -/
private lemma wishartMinEigenvalue_tail_prefactor_le {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    (2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
        (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ)) ≤
      (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)))⁻¹ *
        (Real.exp 1 * Real.sqrt ((2 * (k : ℝ) + p) / 2) / ((p : ℝ) + 1)) ^ (p + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hst := Stirling.le_factorial_stirling (p + 1); push_cast at hst
  have h2G : (2 : ℝ) ^ (((p : ℝ) + 1) / 2) *
        (Real.Gamma (((k : ℝ) + p + 1) / 2) / Real.Gamma ((k : ℝ) / 2)) ≤
      (Real.sqrt ((2 * (k : ℝ) + p) / 2)) ^ (p + 1) := by
    calc _ ≤ (2 : ℝ) ^ (((p : ℝ) + 1) / 2) * ((2 * (k : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left (gamma_ratio_le_rpow hk p) (by positivity)
      _ = ((2 * (k : ℝ) + p) / 2) ^ (((p : ℝ) + 1) / 2) := by
          rw [← Real.mul_rpow two_pos.le (by positivity)]; congr 1; ring
      _ = (Real.sqrt ((2 * (k : ℝ) + p) / 2)) ^ (p + 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  calc _ = ((2 : ℝ) ^ (((p : ℝ) + 1) / 2) *
          (Real.Gamma (((k : ℝ) + p + 1) / 2) / Real.Gamma ((k : ℝ) / 2))) /
          ((p + 1).factorial : ℝ) := by ring
    _ ≤ (Real.sqrt ((2 * (k : ℝ) + p) / 2)) ^ (p + 1) /
          (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)) * (((p : ℝ) + 1) / Real.exp 1) ^ (p + 1)) :=
        div_le_div₀ (by positivity) h2G (by positivity) hst
    _ = (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)))⁻¹ *
          (Real.exp 1 * Real.sqrt ((2 * (k : ℝ) + p) / 2) / ((p : ℝ) + 1)) ^ (p + 1) := by
        rw [div_pow, div_pow, mul_pow]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * ((p : ℝ) + 1))).ne',
          (pow_pos hp1 (p + 1)).ne', (pow_pos (Real.exp_pos 1) (p + 1)).ne']

/-- Exact Householder lower-tail bound on `{W | wishartMinEigenvalue W < ε}` (`k ≥ 1`, `ε > 0`). -/
private lemma measure_minEigenvalue_lt_le_exact {k p : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    nonsingularWishartMeasure ((k : ℝ) + p) (1 : Mat k) {W | wishartMinEigenvalue W < ε} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
          (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ)) * ε ^ (((p : ℝ) + 1) / 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcast : (((m + 1 : ℕ) : ℝ) + p) = (m : ℝ) + 1 + p := by push_cast; ring
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hμ_eq : nonsingularWishartMeasure ((m : ℝ) + 1 + p) (1 : Mat (m + 1))
        {W | wishartMinEigenvalue W < ε} =
      ∫⁻ W : Sym (m + 1), (Set.Iio ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (wishartMinEigenvalue W)
        ∂nonsingularWishartMeasure ((m : ℝ) + 1 + p) 1 := by
    change nonsingularWishartMeasure ((m : ℝ) + 1 + p) (1 : Mat (m + 1))
      (wishartMinEigenvalue ⁻¹' Set.Iio ε) = _
    rw [← lintegral_indicator_one (measurableSet_Iio.preimage (measurable_wishartMinEigenvalue _))]
    exact lintegral_congr fun W ↦ by by_cases h : wishartMinEigenvalue W < ε <;> simp [h]
  rw [hcast, hμ_eq, lintegral_minEigenvalue_nonsingularWishartMeasure_eq
      (measurable_const.indicator measurableSet_Iio)]
  have hn2 : (m : ℝ) - 1 < ((m : ℝ) + 1 + p) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have : IsProbabilityMeasure (nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) (1 : Mat m)) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn2
  have hinner_le : ∀ lam ∈ Set.Ioi (0 : ℝ),
      ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
        ∂(nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1) ≤ 1 := fun lam (hlam : 0 < lam) ↦ by
    have hms : MeasurableSet {B : Sym m | ((B : Mat m) - lam • 1).PosDef} :=
      ((isOpen_posDefMatrix m).preimage (continuous_id.sub (continuous_const : Continuous fun _ ↦
        lam • (⟨1, Matrix.isHermitian_one⟩ : Sym m)))).measurableSet
    calc _ ≤ ∫⁻ _B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef}, (1 : ℝ≥0∞)
            ∂(nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1) := by
          refine setLIntegral_mono_ae' hms ?_
          filter_upwards [ae_posDef_nonsingularWishartMeasure _ _] with B hB hBlam
          have h1 := det_sub_smul_div_det_le_exp_neg_trace_inv hB hBlam
          have htr_nn : 0 ≤ (B : Mat m)⁻¹.trace :=
            Finset.sum_nonneg fun _ _ ↦ hB.inv.posSemidef.diag_nonneg
          exact (ENNReal.ofReal_le_ofReal (h1.trans (Real.exp_le_one_iff.mpr (by nlinarith))))
            |>.trans_eq ENNReal.ofReal_one
      _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact prob_le_one
  have hlam_bound : ∫⁻ lam in Set.Ioi (0 : ℝ),
        (Set.Iio ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
          ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
            ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
            ∂(nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1) ≤
      ENNReal.ofReal (ε ^ (((p : ℝ) + 1) / 2) / (((p : ℝ) + 1) / 2)) := by
    calc _ ≤ ∫⁻ lam in Set.Ioi (0 : ℝ),
            (Set.Iio ε).indicator (fun lam ↦ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2))) lam := by
          refine setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ ?_
          have hlam0 : 0 < lam := hlam
          by_cases hlt : lam < ε
          · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), one_mul]
            calc _ ≤ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) * 1 := by
                  gcongr; exact hinner_le lam hlam
              _ ≤ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2)) := by
                  rw [mul_one]; exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
                    (Real.rpow_nonneg hlam0.le _) (Real.exp_le_one_iff.mpr (by linarith)))
          · simp [Set.indicator_of_notMem (fun h ↦ hlt (Set.mem_Iio.mp h))]
      _ = ∫⁻ lam in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (lam ^ (((p : ℝ) + 1) / 2 - 1)) := by
          rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
            show Set.Iio ε ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 ε by ext x; simp [and_comm]]
          exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by congr 2; ring
      _ = ENNReal.ofReal (ε ^ (((p : ℝ) + 1) / 2) / (((p : ℝ) + 1) / 2)) :=
          lintegral_Ioo_rpow_eq hε (by positivity)
  calc _ ≤ ENNReal.ofReal (2 ^ (((p : ℝ) - 1) / 2) * Real.Gamma (((m + 1 + p : ℝ) + 1) / 2) /
            (Real.Gamma ((m + 1 : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1))) *
          ENNReal.ofReal (ε ^ (((p : ℝ) + 1) / 2) / (((p : ℝ) + 1) / 2)) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((p : ℝ) + 1) / 2) *
          Real.Gamma (((m : ℝ) + 1 + p + 1) / 2) /
          (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * ((p + 1).factorial : ℝ)) *
          ε ^ (((p : ℝ) + 1) / 2)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by positivity)
          (Real.Gamma_pos_of_pos (by positivity)).le) (mul_nonneg
          (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos (by positivity)).le))]
        congr 1
        have hfac : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * Real.Gamma ((p : ℝ) + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.Gamma_nat_eq_factorial]; push_cast; ring
        have h2 : (2 : ℝ) ^ (((p : ℝ) + 1) / 2) = (2 : ℝ) ^ (((p : ℝ) - 1) / 2) * 2 := by
          rw [show ((p : ℝ) + 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add two_pos,
            Real.rpow_one]
        rw [show ((m + 1 : ℕ) : ℝ) / 2 = ((m : ℝ) + 1) / 2 by push_cast; ring, hfac, h2]
        field_simp [(Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℝ) / 2)).ne',
          (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1)).ne',
          show (p : ℝ) + 1 ≠ 0 by positivity]

/-- **Chen–Dongarra smallest-eigenvalue lower-tail bound (`ε` form).** For all `k ≥ 1`, `p : ℕ`,
and `ε > 0`, `P(W ≻ 0 ∧ λ_min(W) < ε) ≤ (e * √(k + p) / (p + 1) * √ε) ^ (p + 1)`. -/
theorem measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow {k p : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧ wishartMinEigenvalue W < ε} ≤
      (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1) * Real.sqrt ε) ^ (p + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hinv1 : (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by
      nlinarith [Real.pi_gt_three, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]))
  have hpref : (2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
        (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ)) ≤
      (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) ^ (p + 1) := by
    calc _ ≤ (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)))⁻¹ *
            (Real.exp 1 * Real.sqrt ((2 * (k : ℝ) + p) / 2) / ((p : ℝ) + 1)) ^ (p + 1) :=
          wishartMinEigenvalue_tail_prefactor_le hk p
      _ ≤ 1 * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) ^ (p + 1) := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) p]
      _ = _ := one_mul _
  have hsub : {W : Sym k | (W : Mat k).PosDef ∧ wishartMinEigenvalue W < ε} ⊆
      {W | wishartMinEigenvalue W < ε} := fun _ h ↦ h.2
  have hbound : nonsingularWishartMeasure ((k : ℝ) + p) (1 : Mat k)
        {W | (W : Mat k).PosDef ∧ wishartMinEigenvalue W < ε} ≤
      ENNReal.ofReal ((Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1) *
        Real.sqrt ε) ^ (p + 1)) := by
    calc _ ≤ nonsingularWishartMeasure ((k : ℝ) + p) (1 : Mat k)
            {W | wishartMinEigenvalue W < ε} := measure_mono hsub
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
            (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ)) * ε ^ (((p : ℝ) + 1) / 2)) :=
          measure_minEigenvalue_lt_le_exact hk hε
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow, show (Real.sqrt ε) ^ (p + 1) = ε ^ (((p : ℝ) + 1) / 2) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
            congr 1; push_cast; ring]
          exact mul_le_mul_of_nonneg_right hpref (by positivity)
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
    ENNReal.ofReal_ne_top).mpr hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- **Chen–Dongarra smallest-eigenvalue lower-tail bound (`t` form).** For all `k ≥ 1`, `p : ℕ`,
and `t > 0`,
`P(W ≻ 0 ∧ λ_min(W) < ((p + 1) / (t * e * √(k + p))) ^ 2) ≤ t ^ (-(p + 1))`. -/
theorem measureReal_minEigenvalue_lt_nonsingularWishartMeasure {k p : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
          wishartMinEigenvalue W <
            (((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2}
      ≤ t ^ (-((p : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set c : ℝ := ((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p))
  have hc : 0 < c := by positivity
  refine (measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow (p := p) hk
    (sq_pos_of_pos hc)).trans_eq ?_
  rw [Real.sqrt_sq hc.le, show Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1) * c = t⁻¹ by
    simp only [c]; field_simp [(Real.exp_pos 1).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < k + p)).ne',
      show (p : ℝ) + 1 ≠ 0 by positivity, ht.ne'],
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht.le]; push_cast; rfl

/-- Layer-cake `lintegral` upper bound on `(wishartMinEigenvalue W)⁻¹` in terms of `A_{k,p}`. -/
private lemma lintegral_inv_minEigenvalue_le_exact {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    ∫⁻ W : Sym k, ENNReal.ofReal (wishartMinEigenvalue W)⁻¹
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      ENNReal.ofReal ((((p : ℝ) + 1) / ((p : ℝ) - 1)) *
        ((2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
          (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ))) ^ (2 / ((p : ℝ) + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set μ := nonsingularWishartMeasure (((m + 1 : ℕ) : ℝ) + p) (1 : Mat (m + 1))
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by linarith)
  set A : ℝ := (2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma ((((m + 1 : ℕ) : ℝ) + p + 1) / 2) /
      (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * ((p + 1).factorial : ℝ))
  have hA : 0 < A := div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity))
  set c0 : ℝ := A ^ (2 / ((p : ℝ) + 1)); have hc0 : 0 < c0 := Real.rpow_pos_of_pos hA _
  have hnn : 0 ≤ᵐ[μ] fun W ↦ (wishartMinEigenvalue W)⁻¹ :=
    (ae_posDef_nonsingularWishartMeasure _ _).mono fun _ hW ↦
      inv_nonneg.mpr (wishartMinEigenvalue_pos hW).le
  rw [lintegral_eq_lintegral_meas_lt μ hnn
      ((measurable_wishartMinEigenvalue (m + 1)).inv).aemeasurable,
    (Set.Ioc_union_Ioi_eq_Ioi hc0.le).symm,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have hpart1 : ∫⁻ x in Set.Ioc (0 : ℝ) c0, μ {W | x < (wishartMinEigenvalue W)⁻¹} ≤
      ENNReal.ofReal c0 :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
      (by simp [Real.volume_Ioc])
  have hpart2 : ∫⁻ x in Set.Ioi c0, μ {W | x < (wishartMinEigenvalue W)⁻¹} ≤
      ENNReal.ofReal ((2 / ((p : ℝ) - 1)) * c0) := by
    have htail : ∀ x ∈ Set.Ioi c0, μ {W | x < (wishartMinEigenvalue W)⁻¹} ≤
        ENNReal.ofReal (A * x ^ (-(((p : ℝ) + 1) / 2))) := fun x hx ↦ by
      have hx0 : 0 < x := hc0.trans hx
      have hsub : {W : Sym (m + 1) | x < (wishartMinEigenvalue W)⁻¹} ⊆
          {W | wishartMinEigenvalue W < x⁻¹} := fun W hW ↦
        (lt_inv_comm₀ hx0 (inv_pos.mp (hx0.trans hW))).mp hW
      calc _ ≤ μ {W | wishartMinEigenvalue W < x⁻¹} := measure_mono hsub
        _ ≤ ENNReal.ofReal (A * (x⁻¹) ^ (((p : ℝ) + 1) / 2)) :=
            measure_minEigenvalue_lt_le_exact (Nat.succ_pos m) (inv_pos.mpr hx0)
        _ = ENNReal.ofReal (A * x ^ (-(((p : ℝ) + 1) / 2))) := by
            rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
    calc _ ≤ ∫⁻ x in Set.Ioi c0, ENNReal.ofReal (A * x ^ (-(((p : ℝ) + 1) / 2))) :=
          setLIntegral_mono' measurableSet_Ioi htail
      _ = ENNReal.ofReal A * ∫⁻ x in Set.Ioi c0, ENNReal.ofReal (x ^ (-(((p : ℝ) + 1) / 2))) := by
          simp_rw [ENNReal.ofReal_mul hA.le]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal ((2 / ((p : ℝ) - 1)) * c0) := by
          have hexp : -(((p : ℝ) + 1) / 2) < -1 := by linarith
          have hnn_x : 0 ≤ᵐ[volume.restrict (Set.Ioi c0)] fun x : ℝ ↦ x ^ (-(((p : ℝ) + 1) / 2)) :=
            (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ Real.rpow_nonneg (hc0.trans hx).le _
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hexp hc0) hnn_x,
            integral_Ioi_rpow_of_lt hexp hc0, ← ENNReal.ofReal_mul hA.le]
          congr 1
          rw [show c0 ^ (-(((p : ℝ) + 1) / 2) + 1) = A⁻¹ * c0 by
              simp only [c0]; rw [← Real.rpow_mul hA.le, ← Real.rpow_neg_one A, ← Real.rpow_add hA]
              congr 1; field_simp [show (p : ℝ) + 1 ≠ 0 by linarith],
            show -(((p : ℝ) + 1) / 2) + 1 = -(((p : ℝ) - 1) / 2) by ring]
          field_simp [hA.ne', hp1_sub.ne']
  calc _ ≤ ENNReal.ofReal c0 + ENNReal.ofReal ((2 / ((p : ℝ) - 1)) * c0) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((((p : ℝ) + 1) / ((p : ℝ) - 1)) * c0) := by
        rw [← ENNReal.ofReal_add hc0.le (by positivity)]; congr 1; field_simp [hp1_sub.ne']; ring

/-- For `k ≥ 1` and `p ≥ 2`, `(wishartMinEigenvalue W)⁻¹` is integrable under the standard
nonsingular Wishart law `nonsingularWishartMeasure (k + p) 1`. -/
theorem integrable_inv_minEigenvalue_nonsingularWishartMeasure {k p : ℕ} (hk : 1 ≤ k)
    (hp : 2 ≤ p) :
    Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        (wishartMinEigenvalue W)⁻¹)
      (nonsingularWishartMeasure ((k : ℝ) + p) 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hnn : 0 ≤ᵐ[nonsingularWishartMeasure (((m + 1 : ℕ) : ℝ) + p) (1 : Mat (m + 1))]
      fun W ↦ (wishartMinEigenvalue W)⁻¹ :=
    (ae_posDef_nonsingularWishartMeasure _ _).mono fun _ hW ↦
      inv_nonneg.mpr (wishartMinEigenvalue_pos hW).le
  refine ⟨((measurable_wishartMinEigenvalue (m + 1)).inv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  exact lt_of_le_of_lt (lintegral_inv_minEigenvalue_le_exact (Nat.succ_pos m) hp)
    ENNReal.ofReal_lt_top

/-- **AM–GM + Stirling inverse smallest-eigenvalue moment bound.** For all `k ≥ 1` and `p ≥ 2`,
`E[λ_min(W)⁻¹] ≤ ((2k + p) / (2(k + p))) * (p² / (p² - 1)) * (2π(p + 1)) ^ (-1 / (p + 1)) *
(e² (k + p) / p²)`. -/
theorem integral_inv_minEigenvalue_nonsingularWishartMeasure_le {k p : ℕ} (hk : 1 ≤ k)
    (hp : 2 ≤ p) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        (wishartMinEigenvalue W)⁻¹
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      ((2 * (k : ℝ) + p) / (2 * ((k : ℝ) + p))) *
        ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) *
        (2 * Real.pi * ((p : ℝ) + 1)) ^ (-(1 : ℝ) / ((p : ℝ) + 1)) *
        (Real.exp 1 ^ 2 * ((k : ℝ) + p) / (p : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set μ := nonsingularWishartMeasure (((m + 1 : ℕ) : ℝ) + p) (1 : Mat (m + 1))
  have hnn : 0 ≤ᵐ[μ] fun W ↦ (wishartMinEigenvalue W)⁻¹ :=
    (ae_posDef_nonsingularWishartMeasure _ _).mono fun _ hW ↦
      inv_nonneg.mpr (wishartMinEigenvalue_pos hW).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    ((measurable_wishartMinEigenvalue (m + 1)).inv).aestronglyMeasurable]
  have hL := lintegral_inv_minEigenvalue_le_exact (Nat.succ_pos m) hp
  have htoR := ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL)
    ENNReal.ofReal_ne_top).mpr hL).trans_eq (ENNReal.toReal_ofReal (by positivity))
  refine htoR.trans ?_
  have hpow := Real.rpow_le_rpow (by positivity) (wishartMinEigenvalue_tail_prefactor_le
    (Nat.succ_pos m) p) (show (0 : ℝ) ≤ 2 / ((p : ℝ) + 1) by positivity)
  have h2pi : 0 < 2 * Real.pi * ((p : ℝ) + 1) := by positivity
  have hrhs_pow : ((Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)))⁻¹ *
        (Real.exp 1 * Real.sqrt ((2 * ((m + 1 : ℕ) : ℝ) + p) / 2) / ((p : ℝ) + 1)) ^ (p + 1)) ^
        (2 / ((p : ℝ) + 1)) =
      (2 * Real.pi * ((p : ℝ) + 1)) ^ (-(1 : ℝ) / ((p : ℝ) + 1)) *
        (Real.exp 1 ^ 2 * ((2 * ((m + 1 : ℕ) : ℝ) + p) / 2) / ((p : ℝ) + 1) ^ 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul h2pi.le, ← Real.rpow_neg h2pi.le,
      show -(1 / 2 * (2 / ((p : ℝ) + 1))) = -(1 : ℝ) / ((p : ℝ) + 1) by
        field_simp [show (p : ℝ) + 1 ≠ 0 by linarith],
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (((p + 1 : ℕ) : ℝ) * (2 / ((p : ℝ) + 1))) = (2 : ℕ) by
        push_cast; field_simp [show (p : ℝ) + 1 ≠ 0 by linarith],
      Real.rpow_natCast, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
  rw [hrhs_pow]
  field_simp [hp1_sub.ne', show (p : ℝ) + 1 ≠ 0 by linarith,
    show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith, show (p : ℝ) ≠ 0 by linarith,
    show ((m + 1 : ℕ) : ℝ) + p ≠ 0 by linarith]; ring

/-- Exponentially damped power integral bound: for `0 < L`, `0 < α`, `0 ≤ b`, and `b * L < α`,
`∫⁻ λ ∈ (0, L), λ ^ (α - 1) * exp (-b λ) dλ ≤ L ^ α * exp (-b L) / (α - b L)`. -/
private lemma lintegral_Ioo_rpow_mul_exp_le {L α b : ℝ} (hL : 0 < L) (hα : 0 < α) (hb : 0 ≤ b)
    (hcrit : b * L < α) :
    ∫⁻ lam in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (lam ^ (α - 1) * Real.exp (-(b * lam))) ≤
      ENNReal.ofReal (L ^ α * Real.exp (-(b * L)) / (α - b * L)) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  let f : ℝ → ℝ := fun t ↦ t ^ (α - 1) * Real.exp (-(b * t))
  let F : ℝ → ℝ := fun t ↦ t ^ α * Real.exp (-(b * t))
  let F' : ℝ → ℝ := fun t ↦ (α - b * t) * t ^ (α - 1) * Real.exp (-(b * t))
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
  have hf_int : IntervalIntegrable f volume 0 L := by
    refine hint_rpow.mono_fun (((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp (measurable_id.const_mul b).neg)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hL.le] at ht; have ht0 : 0 ≤ t := ht.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_nonneg _)),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hF'_int : IntervalIntegrable F' volume 0 L := by
    refine (hint_rpow.const_mul α).mono_fun
      ((((measurable_const.sub (measurable_id.const_mul b)).mul
      (measurable_id.pow_const _)).mul
      (Real.measurable_exp.comp (measurable_id.const_mul b).neg)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hL.le] at ht; have ht0 : 0 ≤ t := ht.1.le
    have h1 : 0 ≤ α - b * t := by nlinarith [ht.2]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg ht0 _))
      (Real.exp_nonneg _)), Real.norm_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg ht0 _))]
    exact (mul_le_of_le_one_right (mul_nonneg h1 (Real.rpow_nonneg ht0 _))
      (Real.exp_le_one_iff.mpr (by nlinarith))).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg ht0 _))
  have hF_cont : ContinuousOn F (Set.Icc 0 L) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le).mul
      (Real.continuous_exp.comp (continuous_id.const_mul b).neg).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo 0 L, HasDerivAt F (F' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(b * x))) (-b * Real.exp (-(b * t))) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).neg.exp
    convert h1.mul h2 using 1; simp only [F']
    rw [show t ^ α = t * t ^ (α - 1) by
      rw [← Real.rpow_one_add' ht.1.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring]; ring
  have hmono : (α - b * L) * ∫ t in (0 : ℝ)..L, f t ≤ ∫ t in (0 : ℝ)..L, F' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le (hf_int.const_mul _) hF'_int fun t ht ↦ ?_
    have hle : α - b * L ≤ α - b * t := by nlinarith [ht.2]
    rw [show (α - b * L) * (t ^ (α - 1) * Real.exp (-(b * t))) =
      (α - b * L) * t ^ (α - 1) * Real.exp (-(b * t)) by ring]
    simp only [F']; gcongr; exact Real.rpow_nonneg ht.1 _
  have hI_le : ∫ t in (0 : ℝ)..L, f t ≤ L ^ α * Real.exp (-(b * L)) / (α - b * L) := by
    rw [le_div_iff₀ (by linarith : 0 < α - b * L), mul_comm]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hF_cont hF_deriv hF'_int
    simpa [F, Real.zero_rpow hα.ne'] using hmono.trans hftc.le
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hf_int)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (by rwa [← intervalIntegral.integral_of_le hL.le])

/-- AM–GM + $\chi^2_{p+3}$ MGF bound on the Householder determinant factor:
for `m ≥ 1`, `p : ℕ`, `0 < lam`, and `lam ≤ lam0`,
`∫⁻ B in {B | B - lam • 1 ≻ 0}, det(B - lam • 1) / det B ≤ (5 / 4) ^ ((p + 3) / 2) * exp (-b * lam)`
where `b = 2 * √(m / (10 * lam0))`. -/
private lemma lintegral_det_sub_div_det_le_amgm {m p : ℕ} (hm : 1 ≤ m) {lam lam0 : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ lam0) :
    ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).det /
          (B : Matrix (Fin m) (Fin m) ℝ).det)
        ∂nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1 ≤
      ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) *
        Real.exp (-(2 * Real.sqrt ((m : ℝ) / (10 * lam0)) * lam))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlam0 : 0 < lam0 := hlam.trans_le hle
  set n : ℝ := ((m : ℝ) + 1 + p) + 1
  have hn : (m : ℝ) - 1 < n := by simp only [n]; linarith [Nat.cast_nonneg (α := ℝ) p]
  set b : ℝ := 2 * Real.sqrt ((m : ℝ) / (10 * lam0))
  have hstep1 : ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
        ∂nonsingularWishartMeasure n 1 ≤
      ∫⁻ A : Sym m, ENNReal.ofReal (Real.exp (-lam * (A : Mat m).trace))
        ∂inverseWishartMeasure n 1 := by
    have htr_m : Measurable fun A : Sym m ↦
        ENNReal.ofReal (Real.exp (-lam * (A : Mat m).trace)) := by
      have htr : Measurable fun A : Sym m ↦ (A : Mat m).trace :=
        Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
      exact (Real.measurable_exp.comp (htr.const_mul (-lam))).ennreal_ofReal
    have hms : MeasurableSet {B : Sym m | ((B : Mat m) - lam • 1).PosDef} :=
      ((isOpen_posDefMatrix m).preimage (continuous_id.sub (continuous_const : Continuous fun _ ↦
        lam • (⟨1, Matrix.isHermitian_one⟩ : Sym m)))).measurableSet
    rw [← lintegral_indicator hms, inverseWishartMeasure_def, inv_one,
      lintegral_map htr_m measurable_symmetricInv]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_posDef_nonsingularWishartMeasure n (1 : Mat m)] with B hB
    simp only [coe_symmetricInv]
    by_cases hBlam : ((B : Mat m) - lam • 1).PosDef
    · rw [Set.indicator_of_mem hBlam]
      exact ENNReal.ofReal_le_ofReal (det_sub_smul_div_det_le_exp_neg_trace_inv hB hBlam)
    · rw [Set.indicator_of_notMem hBlam]; exact zero_le
  have hjensen : ∀ A : Sym m,
      ENNReal.ofReal (Real.exp (-lam * (A : Mat m).trace)) ≤
        ENNReal.ofReal (m : ℝ)⁻¹ * ∑ i : Fin m,
          ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i)) := fun A ↦ by
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (-(lam * (m : ℝ)) * x)) :=
      convexOn_exp.comp_affineMap (LinearMap.toAffineMap (LinearMap.mulLeft ℝ (-(lam * (m : ℝ)))))
    have hJ := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (p := fun i : Fin m ↦ (A : Mat m) i i)
      (fun _ _ ↦ by positivity) (by simp [hmpos.ne']) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    have harg : -(lam * (m : ℝ)) * ((m : ℝ)⁻¹ * ∑ i : Fin m, (A : Mat m) i i) =
        -lam * (A : Mat m).trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← mul_assoc, show -(lam * (m : ℝ)) * (m : ℝ)⁻¹ = -lam by field_simp [hmpos.ne']]
    rw [harg] at hJ
    calc ENNReal.ofReal (Real.exp (-lam * (A : Mat m).trace))
        ≤ ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m,
            Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i)) := ENNReal.ofReal_le_ofReal hJ
      _ = ENNReal.ofReal (m : ℝ)⁻¹ * ∑ i : Fin m,
            ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  have hdiag_le : ∀ i : Fin m,
      ∫⁻ A : Sym m, ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i))
          ∂inverseWishartMeasure n 1 ≤
        ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * Real.exp (-(b * lam))) := fun i ↦ by
    have hmap := map_coe_apply_inverseWishartMeasure_one (p := m) (n := n) hn i
    have hshape : (n - (m : ℝ) + 1) / 2 = ((p : ℝ) + 3) / 2 := by simp only [n]; ring
    rw [hshape] at hmap
    have hmeas_e : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * x)) :=
      (Real.measurable_exp.comp (measurable_id.const_mul _)).ennreal_ofReal
    set ν : ℝ := (p : ℝ) + 3
    have hν : 0 < ν := by positivity
    have hl1 : ∫⁻ A : Sym m, ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i))
          ∂inverseWishartMeasure n 1 =
        ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) / z))
          ∂Probability.chiSquaredMeasure ν := by
      rw [← lintegral_map hmeas_e (selfAdjoint.measurable_coe_apply i i), hmap,
        Probability.inverseGammaMeasure_of_pos (by positivity) (by norm_num),
        ← Probability.chiSquaredMeasure_eq_gammaMeasure hν, lintegral_map hmeas_e measurable_inv]
      exact lintegral_congr fun z ↦ by rw [div_eq_mul_inv]
    rw [hl1]
    have hpt : ∀ᵐ z ∂Probability.chiSquaredMeasure ν,
        ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) / z)) ≤
          ENNReal.ofReal (Real.exp (-(b * lam))) *
            ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * z)) := by
      filter_upwards [Probability.ae_pos_chiSquaredMeasure hν] with z hz
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hamgm : 2 * Real.sqrt (lam * (m : ℝ) / 10) ≤ lam * (m : ℝ) / z + (1 / 10 : ℝ) * z := by
        have hsq : 0 ≤ (Real.sqrt (lam * (m : ℝ) / z) - Real.sqrt ((1 / 10 : ℝ) * z)) ^ 2 :=
          sq_nonneg _
        have hprod : Real.sqrt (lam * (m : ℝ) / z) * Real.sqrt ((1 / 10 : ℝ) * z) =
            Real.sqrt (lam * (m : ℝ) / 10) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hz.ne']
        have h1 : Real.sqrt (lam * (m : ℝ) / z) ^ 2 = lam * (m : ℝ) / z :=
          Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt ((1 / 10 : ℝ) * z) ^ 2 = (1 / 10 : ℝ) * z :=
          Real.sq_sqrt (by positivity)
        nlinarith
      have hlin : b * lam ≤ 2 * Real.sqrt (lam * (m : ℝ) / 10) := by
        simp only [b]
        rw [show 2 * Real.sqrt ((m : ℝ) / (10 * lam0)) * lam =
            2 * (Real.sqrt ((m : ℝ) / (10 * lam0)) * lam) by ring]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        calc Real.sqrt ((m : ℝ) / (10 * lam0)) * lam
            = Real.sqrt ((m : ℝ) / (10 * lam0) * lam ^ 2) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
          _ ≤ Real.sqrt (lam * (m : ℝ) / 10) := by
                refine Real.sqrt_le_sqrt ?_
                rw [show (m : ℝ) / (10 * lam0) * lam ^ 2 = (lam * (m : ℝ) / 10) * (lam / lam0) by
                  field_simp [hlam0.ne']]
                exact mul_le_of_le_one_right (by positivity) ((div_le_one hlam0).mpr hle)
      rw [neg_div]; linarith
    have hmgf : ∫ z : ℝ, Real.exp ((1 / 10 : ℝ) * z) ∂Probability.chiSquaredMeasure ν =
        (5 / 4 : ℝ) ^ (ν / 2) := by
      have h := Probability.mgf_id_chiSquaredMeasure hν.le (t := 1 / 10) (by norm_num)
      simp only [mgf, id_eq] at h
      rw [h, show (1 - 2 * (1 / 10 : ℝ)) = (5 / 4 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
    have hint : Integrable (fun z : ℝ ↦ Real.exp ((1 / 10 : ℝ) * z))
        (Probability.chiSquaredMeasure ν) := by
      have hmem : (1 / 10 : ℝ) ∈ integrableExpSet id (Probability.chiSquaredMeasure ν) := by
        rw [Probability.integrableExpSet_id_chiSquaredMeasure hν]
        exact Set.mem_Iio.mpr (by norm_num)
      simpa [integrableExpSet, id_eq] using hmem
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-(b * lam))) *
              ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * z))
              ∂Probability.chiSquaredMeasure ν := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (Real.exp (-(b * lam))) *
            ∫⁻ z, ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * z))
              ∂Probability.chiSquaredMeasure ν :=
          lintegral_const_mul _
            (Real.measurable_exp.comp (measurable_id.const_mul _)).ennreal_ofReal
      _ = ENNReal.ofReal (Real.exp (-(b * lam))) * ENNReal.ofReal ((5 / 4 : ℝ) ^ (ν / 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), hmgf]
      _ = ENNReal.ofReal ((5 / 4 : ℝ) ^ (ν / 2) * Real.exp (-(b * lam))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  calc _ ≤ ∫⁻ A : Sym m, ENNReal.ofReal (m : ℝ)⁻¹ * ∑ i : Fin m,
            ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i))
          ∂inverseWishartMeasure n 1 := hstep1.trans (lintegral_mono hjensen)
    _ = ENNReal.ofReal (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫⁻ A : Sym m, ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i))
            ∂inverseWishartMeasure n 1 := by
        have hm_i : ∀ i : Fin m,
            Measurable fun A : Sym m ↦
              ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)) * (A : Mat m) i i)) :=
          fun i ↦ (Real.measurable_exp.comp
            ((selfAdjoint.measurable_coe_apply i i).const_mul _)).ennreal_ofReal
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ ↦ hm_i i]
    _ ≤ ENNReal.ofReal (m : ℝ)⁻¹ * ∑ _i : Fin m,
          ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * Real.exp (-(b * lam))) := by
        gcongr with i; exact hdiag_le i
    _ = ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * Real.exp (-(b * lam))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ hmpos.ne', ENNReal.ofReal_one, one_mul]

/-- Purely real Stirling + Taylor coefficient bound for the AM–GM $\chi^2_{p+3}$ MGF estimate:
for `30 ≤ p` and `2 * p ≤ m`, the combined constant in front of `S = e²(m + 1 + p)/p²` is
at most `17 / 20`. -/
private lemma damped_amgm_coeff_le {m p : ℕ} (hp : 30 ≤ p) (hm : 2 * p ≤ m) :
    let S : ℝ := Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) + p) / (p : ℝ) ^ 2
    let lam0 : ℝ := (5 / 4 : ℝ) / S
    let C : ℝ := (2 : ℝ) ^ (((p : ℝ) - 1) / 2) * Real.Gamma ((((m + 1 : ℕ) : ℝ) + p + 1) / 2) /
        (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1))
    let b : ℝ := 2 * Real.sqrt ((m : ℝ) / (10 * lam0))
    (4 / 5 : ℝ) + C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) / S *
      (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0)) ≤ 17 / 20 := by
  intro S lam0 C b
  have hpR : (30 : ℝ) ≤ p := by exact_mod_cast hp
  have hmR : (2 : ℝ) * p ≤ m := by exact_mod_cast hm
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hp_pos : (0 : ℝ) < p := by linarith
  have hkp_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + p := by positivity
  have hS : 0 < S := by positivity
  have hlam0 : 0 < lam0 := by positivity
  have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq2_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < (14143 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set ρ : ℝ := (p : ℝ) / (((m + 1 : ℕ) : ℝ) + p)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_le : ρ ≤ 1 / 3 := by
    simp only [ρ, hm_cast]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hbm : b * lam0 = (p : ℝ) / (Real.exp 1 * Real.sqrt 2) *
      Real.sqrt ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) := by
    have hlam_eq : lam0 = (5 / 4 : ℝ) * (p : ℝ) ^ 2 /
        (Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) + p)) := by
      simp only [lam0, S]; field_simp [hp_pos.ne', hkp_pos.ne', (Real.exp_pos 1).ne']
    have hprod : b * lam0 = 2 * Real.sqrt ((m : ℝ) * lam0 / 10) := by
      simp only [b]
      rw [mul_assoc, show Real.sqrt ((m : ℝ) / (10 * lam0)) * lam0 =
          Real.sqrt ((m : ℝ) / (10 * lam0) * lam0 ^ 2) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlam0.le]]
      congr 2; field_simp [hlam0.ne']
    rw [hprod, hlam_eq]
    have harg : (m : ℝ) * ((5 / 4 : ℝ) * (p : ℝ) ^ 2 /
          (Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) + p))) / 10 =
        ((p : ℝ) / (2 * Real.exp 1)) ^ 2 * ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) / 2 := by
      field_simp [hkp_pos.ne', (Real.exp_pos 1).ne']; ring
    rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr two_pos).ne']
  have hblam_hi : b * lam0 ≤ (27 / 100 : ℝ) * (p : ℝ) := by
    rw [hbm]
    have hsq1 : Real.sqrt ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) ≤ 1 :=
      (Real.sqrt_le_sqrt (by rw [div_le_one hkp_pos, hm_cast]; linarith)).trans_eq Real.sqrt_one
    have hinv : 1 / (Real.exp 1 * Real.sqrt 2) ≤ 27 / 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc _ ≤ (p : ℝ) / (Real.exp 1 * Real.sqrt 2) * 1 :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = (1 / (Real.exp 1 * Real.sqrt 2)) * (p : ℝ) := by ring
      _ ≤ (27 / 100 : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hinv hp_pos.le
  have hdenom_lo : (1 / 5 : ℝ) * (p : ℝ) ≤ ((p : ℝ) - 1) / 2 - b * lam0 := by linarith
  have hC_lam : C * lam0 ^ (((p : ℝ) - 1) / 2) / S ≤
      (Real.sqrt (p : ℝ) / (2 * Real.exp 1 * Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)))) *
        (5 / 4 : ℝ) ^ ((p : ℝ) / 2) *
        ((2 * ((m + 1 : ℕ) : ℝ) + p) / (2 * (((m + 1 : ℕ) : ℝ) + p))) ^
          (((p : ℝ) + 1) / 2) := by
    have hG := gamma_ratio_le_rpow (Nat.succ_pos m) p
    have hst := Stirling.le_factorial_stirling p
    rw [← Real.Gamma_nat_eq_factorial] at hst
    have hC_ub : C ≤ (2 : ℝ) ^ (((p : ℝ) - 1) / 2) *
        ((2 * ((m + 1 : ℕ) : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) /
        (Real.sqrt (2 * Real.pi * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p) := by
      simp only [C]
      rw [show (2 : ℝ) ^ (((p : ℝ) - 1) / 2) * Real.Gamma ((((m + 1 : ℕ) : ℝ) + p + 1) / 2) /
            (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1)) =
          ((2 : ℝ) ^ (((p : ℝ) - 1) / 2) * (Real.Gamma ((((m + 1 : ℕ) : ℝ) + p + 1) / 2) /
            Real.Gamma (((m + 1 : ℕ) : ℝ) / 2))) / Real.Gamma ((p : ℝ) + 1) by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hG (by positivity))
        (by positivity) hst
    have hlam_eq : lam0 ^ (((p : ℝ) - 1) / 2) / S =
        (5 / 4 : ℝ) ^ (((p : ℝ) - 1) / 2) * (p : ℝ) ^ (p + 1) /
          (Real.exp 1 ^ (p + 1) * (((m + 1 : ℕ) : ℝ) + p) ^ (((p : ℝ) + 1) / 2)) := by
      have h1 : lam0 ^ (((p : ℝ) - 1) / 2) / S = lam0 ^ (((p : ℝ) + 1) / 2) / (5 / 4 : ℝ) := by
        rw [show ((p : ℝ) + 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add hlam0,
          Real.rpow_one, mul_div_assoc,
          show lam0 / (5 / 4 : ℝ) = S⁻¹ by simp only [lam0]; field_simp [hS.ne']]
        ring
      rw [h1]
      have hdiv : lam0 = ((5 / 4 : ℝ) * (p : ℝ) ^ 2) /
          (Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) + p)) := by
        simp only [lam0, S]; field_simp [hp_pos.ne', hkp_pos.ne', (Real.exp_pos 1).ne']
      rw [hdiv, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hkp_pos.le,
        ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
        show ((2 : ℕ) : ℝ) * (((p : ℝ) + 1) / 2) = ((p + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, ← Real.rpow_natCast (Real.exp 1) 2,
        ← Real.rpow_mul (Real.exp_pos 1).le,
        show ((2 : ℕ) : ℝ) * (((p : ℝ) + 1) / 2) = ((p + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show (5 / 4 : ℝ) ^ (((p : ℝ) + 1) / 2) =
          (5 / 4 : ℝ) * (5 / 4 : ℝ) ^ (((p : ℝ) - 1) / 2) by
          rw [show ((p : ℝ) + 1) / 2 = 1 + ((p : ℝ) - 1) / 2 by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]]
      field_simp [(pow_pos (Real.exp_pos 1) (p + 1)).ne',
        (Real.rpow_pos_of_pos hkp_pos (((p : ℝ) + 1) / 2)).ne']
    have h2_split : (2 : ℝ) ^ (((p : ℝ) - 1) / 2) *
          ((2 * ((m + 1 : ℕ) : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) /
          (((m + 1 : ℕ) : ℝ) + p) ^ (((p : ℝ) + 1) / 2) =
        (1 / 2 : ℝ) * ((2 * ((m + 1 : ℕ) : ℝ) + p) /
          (2 * (((m + 1 : ℕ) : ℝ) + p))) ^ (((p : ℝ) + 1) / 2) := by
      rw [show (2 : ℝ) ^ (((p : ℝ) - 1) / 2) = (1 / 2 : ℝ) * (2 : ℝ) ^ (((p : ℝ) + 1) / 2) by
          rw [show ((p : ℝ) + 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add two_pos,
            Real.rpow_one]; ring,
        mul_assoc, ← Real.mul_rpow two_pos.le (by positivity), mul_div_assoc,
        ← Real.div_rpow (by positivity) hkp_pos.le]
      congr 2; field_simp [hkp_pos.ne']; ring
    have ha_split : (5 / 4 : ℝ) ^ ((p : ℝ) / 2) =
        (5 / 4 : ℝ) ^ (((p : ℝ) - 1) / 2) * Real.sqrt (5 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hp_sqrt : (p : ℝ) / Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hp_pos).ne', Real.mul_self_sqrt hp_pos.le]
    rw [show C * lam0 ^ (((p : ℝ) - 1) / 2) / S = C * (lam0 ^ (((p : ℝ) - 1) / 2) / S) by ring,
      hlam_eq]
    calc _ ≤ ((2 : ℝ) ^ (((p : ℝ) - 1) / 2) *
            ((2 * ((m + 1 : ℕ) : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) /
            (Real.sqrt (2 * Real.pi * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p)) *
          ((5 / 4 : ℝ) ^ (((p : ℝ) - 1) / 2) * (p : ℝ) ^ (p + 1) /
            (Real.exp 1 ^ (p + 1) * (((m + 1 : ℕ) : ℝ) + p) ^ (((p : ℝ) + 1) / 2))) :=
          mul_le_mul_of_nonneg_right hC_ub (by positivity)
      _ = ((2 : ℝ) ^ (((p : ℝ) - 1) / 2) *
            ((2 * ((m + 1 : ℕ) : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) /
            (((m + 1 : ℕ) : ℝ) + p) ^ (((p : ℝ) + 1) / 2)) *
          ((p : ℝ) / Real.sqrt (p : ℝ)) *
          ((5 / 4 : ℝ) ^ (((p : ℝ) - 1) / 2) / (Real.exp 1 * Real.sqrt (2 * Real.pi))) := by
          rw [div_pow, pow_succ (p : ℝ) p, pow_succ (Real.exp 1) p,
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (p : ℝ)]
          field_simp [(pow_pos hp_pos p).ne', (pow_pos (Real.exp_pos 1) p).ne',
            (Real.exp_pos 1).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
            (Real.sqrt_pos.mpr hp_pos).ne',
            (Real.rpow_pos_of_pos hkp_pos (((p : ℝ) + 1) / 2)).ne']
      _ = _ := by
          rw [h2_split, hp_sqrt, ha_split,
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (5 / 4 : ℝ)]
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5 / 4)).ne', (Real.exp_pos 1).ne']
  have hbeta : (26 / 100 : ℝ) * (p : ℝ) ≤ ((p : ℝ) + 1) * ρ / 4 + b * lam0 := by
    have h1 : 1 - (31 / 30 : ℝ) * ρ ≤ (m : ℝ) / (((m + 1 : ℕ) : ℝ) + p) := by
      simp only [ρ, hm_cast]
      have hsub : 1 - (m : ℝ) / ((m : ℝ) + 1 + p) = ((p : ℝ) + 1) / ((m : ℝ) + 1 + p) := by
        field_simp [show (m : ℝ) + 1 + p ≠ 0 by linarith]; ring
      have : ((p : ℝ) + 1) / ((m : ℝ) + 1 + p) ≤ (31 / 30 : ℝ) * ((p : ℝ) / ((m : ℝ) + 1 + p)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hsq_lo : 1 - (58 / 100 : ℝ) * ρ ≤ Real.sqrt ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) := by
      rw [Real.le_sqrt (by linarith) (by positivity)]; nlinarith
    have hc_lo : (26 / 100 : ℝ) ≤ 1 / (Real.exp 1 * Real.sqrt 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hblam_lo : (26 / 100 : ℝ) * (1 - (58 / 100 : ℝ) * ρ) * (p : ℝ) ≤ b * lam0 := by
      rw [hbm, show (p : ℝ) / (Real.exp 1 * Real.sqrt 2) *
          Real.sqrt ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) =
        (1 / (Real.exp 1 * Real.sqrt 2)) *
          Real.sqrt ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) * (p : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hc_lo hsq_lo (by linarith) (by positivity)) hp_pos.le
    nlinarith
  have hk_elim : ((2 * ((m + 1 : ℕ) : ℝ) + p) / (2 * (((m + 1 : ℕ) : ℝ) + p))) ^
        (((p : ℝ) + 1) / 2) * Real.exp (-(b * lam0)) ≤
      Real.exp (-(26 / 100 : ℝ) * (p : ℝ)) := by
    have hratio : (2 * ((m + 1 : ℕ) : ℝ) + p) / (2 * (((m + 1 : ℕ) : ℝ) + p)) = 1 - ρ / 2 := by
      simp only [ρ]; field_simp [hkp_pos.ne']; ring
    have h1r : 1 - ρ / 2 ≤ Real.exp (-(ρ / 2)) := by
      simpa [sub_eq_neg_add] using Real.add_one_le_exp (-(ρ / 2))
    have hpow_e : (1 - ρ / 2) ^ (((p : ℝ) + 1) / 2) ≤ Real.exp (-(((p : ℝ) + 1) * ρ / 4)) := by
      have h0 : 0 ≤ 1 - ρ / 2 := by rw [← hratio]; positivity
      calc _ ≤ (Real.exp (-(ρ / 2))) ^ (((p : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow h0 h1r (by positivity)
        _ = Real.exp (-(((p : ℝ) + 1) * ρ / 4)) := by rw [← Real.exp_mul]; congr 1; ring
    rw [hratio]
    calc _ ≤ Real.exp (-(((p : ℝ) + 1) * ρ / 4)) * Real.exp (-(b * lam0)) :=
          mul_le_mul_of_nonneg_right hpow_e (Real.exp_nonneg _)
      _ = Real.exp (-(((p : ℝ) + 1) * ρ / 4 + b * lam0)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(26 / 100 : ℝ) * (p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hbase : (5 / 4 : ℝ) ^ ((p : ℝ) / 2) * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) *
        Real.exp (-(26 / 100 : ℝ) * (p : ℝ)) ≤ (3 / 2 : ℝ) * (93 / 100 : ℝ) ^ (15 : ℕ) := by
    have hsplit : (5 / 4 : ℝ) ^ ((p : ℝ) / 2) * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) =
        (5 / 4 : ℝ) ^ ((3 : ℝ) / 2) * (25 / 16 : ℝ) ^ ((p : ℝ) / 2) := by
      rw [show ((p : ℝ) + 3) / 2 = (p : ℝ) / 2 + 3 / 2 by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 5 / 4),
        show (5 / 4 : ℝ) ^ ((p : ℝ) / 2) * ((5 / 4 : ℝ) ^ ((p : ℝ) / 2) *
            (5 / 4 : ℝ) ^ ((3 : ℝ) / 2)) =
          (5 / 4 : ℝ) ^ ((3 : ℝ) / 2) * ((5 / 4 : ℝ) ^ ((p : ℝ) / 2) *
            (5 / 4 : ℝ) ^ ((p : ℝ) / 2)) by ring,
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h32 : (5 / 4 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 / 2 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (5 / 4 : ℝ) ≤ 6 / 5 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have he52 : (1 : ℝ) + (52 / 100) + (52 / 100) ^ 2 / 2 + (52 / 100) ^ 3 / 6 +
        (52 / 100) ^ 4 / 24 ≤ Real.exp (52 / 100) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 52 / 100) 5
    have hstep : (25 / 16 : ℝ) * Real.exp (-(52 / 100 : ℝ)) ≤ 93 / 100 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact (by norm_num : (25 / 16 : ℝ) ≤ (93 / 100 : ℝ) * _).trans
        (mul_le_mul_of_nonneg_left he52 (by norm_num))
    have hpow93 : (25 / 16 : ℝ) ^ ((p : ℝ) / 2) * Real.exp (-(26 / 100 : ℝ) * (p : ℝ)) ≤
        (93 / 100 : ℝ) ^ (15 : ℕ) := by
      calc _ = ((25 / 16 : ℝ) * Real.exp (-(52 / 100 : ℝ))) ^ ((p : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) (Real.exp_nonneg _), ← Real.exp_mul]; congr 2; ring
        _ ≤ (93 / 100 : ℝ) ^ ((p : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hstep (by positivity)
        _ ≤ (93 / 100 : ℝ) ^ (15 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = (93 / 100 : ℝ) ^ (15 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rw [hsplit, mul_assoc]
    exact mul_le_mul h32 hpow93 (by positivity) (by norm_num)
  have hpref : Real.sqrt (p : ℝ) / (2 * Real.exp 1 * Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)) *
        ((1 / 5 : ℝ) * (p : ℝ))) ≤ 5 / (2 * (271828 / 100000 : ℝ) * 15) := by
    have hsqrt15 : (15 : ℝ) ≤ Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)) * Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hEq : Real.sqrt (p : ℝ) / (2 * Real.exp 1 * Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)) *
          ((1 / 5 : ℝ) * (p : ℝ))) =
        5 / (2 * Real.exp 1 * (Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)) * Real.sqrt (p : ℝ))) := by
      have hsq : Real.sqrt (p : ℝ) / (p : ℝ) = (Real.sqrt (p : ℝ))⁻¹ := by
        rw [div_eq_iff hp_pos.ne', inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr hp_pos).ne',
          Real.mul_self_sqrt hp_pos.le]
      rw [show Real.sqrt (p : ℝ) / (2 * Real.exp 1 * Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)) *
            ((1 / 5 : ℝ) * (p : ℝ))) =
          5 * (Real.sqrt (p : ℝ) / (p : ℝ)) /
            (2 * Real.exp 1 * Real.sqrt (2 * Real.pi * (5 / 4 : ℝ))) by ring, hsq]
      field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.exp_pos 1).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (5 / 4 : ℝ))).ne']
    rw [hEq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by gcongr)
  have hmain : C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) / S *
        (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0)) ≤
      (5 / (2 * (271828 / 100000 : ℝ) * 15)) * ((3 / 2 : ℝ) * (93 / 100 : ℝ) ^ (15 : ℕ)) := by
    have hrearr : C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) / S *
          (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0)) =
        (C * lam0 ^ (((p : ℝ) - 1) / 2) / S) * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) *
          (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0)) := by ring
    have hdenom_pos : (0 : ℝ) < ((p : ℝ) - 1) / 2 - b * lam0 := by linarith
    rw [hrearr]
    calc _ ≤ ((Real.sqrt (p : ℝ) / (2 * Real.exp 1 * Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)))) *
            (5 / 4 : ℝ) ^ ((p : ℝ) / 2) *
            ((2 * ((m + 1 : ℕ) : ℝ) + p) / (2 * (((m + 1 : ℕ) : ℝ) + p))) ^
              (((p : ℝ) + 1) / 2)) * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) *
            (Real.exp (-(b * lam0)) / ((1 / 5 : ℝ) * (p : ℝ))) := by gcongr
      _ = (Real.sqrt (p : ℝ) / (2 * Real.exp 1 * Real.sqrt (2 * Real.pi * (5 / 4 : ℝ)) *
            ((1 / 5 : ℝ) * (p : ℝ)))) *
          ((5 / 4 : ℝ) ^ ((p : ℝ) / 2) * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) *
            (((2 * ((m + 1 : ℕ) : ℝ) + p) / (2 * (((m + 1 : ℕ) : ℝ) + p))) ^
              (((p : ℝ) + 1) / 2) * Real.exp (-(b * lam0)))) := by ring
      _ ≤ (5 / (2 * (271828 / 100000 : ℝ) * 15)) *
          ((3 / 2 : ℝ) * (93 / 100 : ℝ) ^ (15 : ℕ)) :=
        mul_le_mul hpref ((mul_le_mul_of_nonneg_left hk_elim (by positivity)).trans hbase)
          (by positivity) (by norm_num)
  have hnum : (4 / 5 : ℝ) +
      (5 / (2 * (271828 / 100000 : ℝ) * 15)) * ((3 / 2 : ℝ) * (93 / 100 : ℝ) ^ (15 : ℕ)) ≤
      17 / 20 := by norm_num
  linarith

/-- **Damped AM–GM $\chi^2_{p+3}$ MGF inverse smallest-eigenvalue moment bound.** For all
`k, p : ℕ` with `30 ≤ p` and `2 * p < k`,
`E[λ_min(W)⁻¹] ≤ (17 / 20) * (e² * (k + p) / p²)`. -/
theorem integral_inv_minEigenvalue_nonsingularWishartMeasure_le_damped {k p : ℕ}
    (hp : 30 ≤ p) (hk : 2 * p < k) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        (wishartMinEigenvalue W)⁻¹
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((k : ℝ) + p) / (p : ℝ) ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 * p ≤ m := by omega
  have hpR : (30 : ℝ) ≤ p := by exact_mod_cast hp
  have hcast : (((m + 1 : ℕ) : ℝ) + p) = (m : ℝ) + 1 + p := by push_cast; ring
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hp_pos : (0 : ℝ) < p := by linarith
  have hkp_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + p := by positivity
  set μ := nonsingularWishartMeasure (((m + 1 : ℕ) : ℝ) + p) (1 : Mat (m + 1))
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by linarith)
  set S : ℝ := Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) + p) / (p : ℝ) ^ 2
  have hS : 0 < S := by positivity
  set lam0 : ℝ := (5 / 4 : ℝ) / S
  have hlam0 : 0 < lam0 := by positivity
  set C : ℝ := (2 : ℝ) ^ (((p : ℝ) - 1) / 2) * Real.Gamma ((((m + 1 : ℕ) : ℝ) + p + 1) / 2) /
      (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1))
  have hC_pos : 0 < C := div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
  set b : ℝ := 2 * Real.sqrt ((m : ℝ) / (10 * lam0))
  have hp1_half : (0 : ℝ) < ((p : ℝ) - 1) / 2 := by linarith
  have hcrit : b * lam0 < ((p : ℝ) - 1) / 2 := by
    have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsq2_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlam_eq : lam0 = (5 / 4 : ℝ) * (p : ℝ) ^ 2 /
        (Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) + p)) := by
      simp only [lam0, S]; field_simp [hp_pos.ne', hkp_pos.ne', (Real.exp_pos 1).ne']
    have hbm : b * lam0 = (p : ℝ) / (Real.exp 1 * Real.sqrt 2) *
        Real.sqrt ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) := by
      have hprod : b * lam0 = 2 * Real.sqrt ((m : ℝ) * lam0 / 10) := by
        simp only [b]
        rw [mul_assoc, show Real.sqrt ((m : ℝ) / (10 * lam0)) * lam0 =
            Real.sqrt ((m : ℝ) / (10 * lam0) * lam0 ^ 2) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlam0.le]]
        congr 2; field_simp [hlam0.ne']
      rw [hprod, hlam_eq]
      have harg : (m : ℝ) * ((5 / 4 : ℝ) * (p : ℝ) ^ 2 /
            (Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) + p))) / 10 =
          ((p : ℝ) / (2 * Real.exp 1)) ^ 2 * ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) / 2 := by
        field_simp [hkp_pos.ne', (Real.exp_pos 1).ne']; ring
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
      field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr two_pos).ne']
    have hsq1 : Real.sqrt ((m : ℝ) / (((m + 1 : ℕ) : ℝ) + p)) ≤ 1 :=
      (Real.sqrt_le_sqrt (by rw [div_le_one hkp_pos, hm_cast]; linarith)).trans_eq Real.sqrt_one
    have hinv : 1 / (Real.exp 1 * Real.sqrt 2) ≤ 27 / 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hle : b * lam0 ≤ (27 / 100 : ℝ) * (p : ℝ) := by
      rw [hbm]
      calc _ ≤ (p : ℝ) / (Real.exp 1 * Real.sqrt 2) * 1 :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = (1 / (Real.exp 1 * Real.sqrt 2)) * (p : ℝ) := by ring
        _ ≤ (27 / 100 : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hinv hp_pos.le
    linarith
  have hnn : 0 ≤ᵐ[μ] fun W ↦ (wishartMinEigenvalue W)⁻¹ :=
    (ae_posDef_nonsingularWishartMeasure _ _).mono fun W hW ↦
      inv_nonneg.mpr (wishartMinEigenvalue_pos hW).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    ((measurable_wishartMinEigenvalue (m + 1)).inv).aestronglyMeasurable]
  have hsplit_ae : ∀ᵐ W ∂μ, ENNReal.ofReal (wishartMinEigenvalue W)⁻¹ ≤
      (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹) (wishartMinEigenvalue W) +
        ENNReal.ofReal lam0⁻¹ := by
    filter_upwards [ae_posDef_nonsingularWishartMeasure (((m + 1 : ℕ) : ℝ) + p)
      (1 : Mat (m + 1))] with W hW
    have hpos : 0 < wishartMinEigenvalue W := wishartMinEigenvalue_pos hW
    by_cases hlt : wishartMinEigenvalue W < lam0
    · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hpos, hlt⟩)]; exact le_self_add
    · rw [Set.indicator_of_notMem (fun h ↦ hlt (Set.mem_Ioo.mp h).2), zero_add]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hlam0 (not_lt.mp hlt))
  have hg_meas : Measurable ((Set.Ioo (0 : ℝ) lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹)) :=
    (measurable_inv.ennreal_ofReal).indicator measurableSet_Ioo
  have htail_hi : ∫⁻ W, ENNReal.ofReal (wishartMinEigenvalue W)⁻¹ ∂μ ≤
      (∫⁻ W, (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹)
          (wishartMinEigenvalue W) ∂μ) + ENNReal.ofReal ((4 / 5 : ℝ) * S) := by
    calc _ ≤ ∫⁻ W, ((Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹)
              (wishartMinEigenvalue W) + ENNReal.ofReal lam0⁻¹) ∂μ := lintegral_mono_ae hsplit_ae
      _ = _ + ENNReal.ofReal lam0⁻¹ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = _ := by congr 2; simp only [lam0]; rw [inv_div]; ring
  have hsmall : ∫⁻ W, (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹)
        (wishartMinEigenvalue W) ∂μ ≤
      ENNReal.ofReal (C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) *
        (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0))) := by
    have hμ_eq : ∫⁻ W, (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹)
          (wishartMinEigenvalue W) ∂μ =
        ENNReal.ofReal C * ∫⁻ lam in Set.Ioi (0 : ℝ),
          (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹) lam *
            ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
            ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
              ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
              ∂nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1 := by
      simp only [μ, hcast]
      rw [lintegral_minEigenvalue_nonsingularWishartMeasure_eq hg_meas]
      congr 2; simp only [C, hm_cast]
    rw [hμ_eq]
    have hdom : ∀ lam ∈ Set.Ioi (0 : ℝ),
        (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹) lam *
          ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
            ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
            ∂nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1 ≤
        (Set.Ioo 0 lam0).indicator (fun lam ↦
          ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2)) *
            ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2 - 1) * Real.exp (-(b * lam)))) lam :=
      fun lam (hlam : 0 < lam) ↦ by
        by_cases hmem : lam ∈ Set.Ioo (0 : ℝ) lam0
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          have hchi := lintegral_det_sub_div_det_le_amgm (p := p) hm1 hlam hmem.2.le
          have hpow_sub : lam⁻¹ * (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) ≤
              lam ^ (((p : ℝ) - 1) / 2 - 1) := by
            rw [show lam ^ (((p : ℝ) - 1) / 2 - 1) = lam⁻¹ * lam ^ (((p : ℝ) - 1) / 2) by
              rw [Real.rpow_sub hlam, Real.rpow_one, div_eq_inv_mul]]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg hlam.le _)
              (Real.exp_le_one_iff.mpr (by linarith))) (inv_nonneg.mpr hlam.le)
          calc _ ≤ (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) *
                  Real.exp (-lam / 2))) *
                ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * Real.exp (-(b * lam))) := by
                gcongr
            _ ≤ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2 - 1)) *
                ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * Real.exp (-(b * lam))) := by
                gcongr; rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
                exact ENNReal.ofReal_le_ofReal hpow_sub
            _ = ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2)) *
                ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2 - 1) * Real.exp (-(b * lam))) := by
                rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc,
                  mul_comm (ENNReal.ofReal (lam ^ _)), mul_assoc,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul, zero_mul]
    have hinner : ∫⁻ lam in Set.Ioi (0 : ℝ),
          (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹) lam *
            ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
            ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
              ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
              ∂nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1 ≤
        ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) *
          (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0))) := by
      calc _ ≤ ∫⁻ lam in Set.Ioi (0 : ℝ), (Set.Ioo 0 lam0).indicator (fun lam ↦
            ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2)) *
              ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2 - 1) * Real.exp (-(b * lam)))) lam :=
            setLIntegral_mono' measurableSet_Ioi hdom
        _ = ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2)) *
              ∫⁻ lam in Set.Ioo (0 : ℝ) lam0,
                ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2 - 1) * Real.exp (-(b * lam))) := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              Set.inter_eq_left.mpr (fun x (hx : x ∈ Set.Ioo (0 : ℝ) lam0) ↦ hx.1),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2)) *
              ENNReal.ofReal (lam0 ^ (((p : ℝ) - 1) / 2) * Real.exp (-(b * lam0)) /
                (((p : ℝ) - 1) / 2 - b * lam0)) := by
            gcongr; exact lintegral_Ioo_rpow_mul_exp_le hlam0 hp1_half (by positivity) hcrit
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) *
              lam0 ^ (((p : ℝ) - 1) / 2) *
              (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0))) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hC_pos.le]; congr 1; ring
  have htot_enn : ∫⁻ W, ENNReal.ofReal (wishartMinEigenvalue W)⁻¹ ∂μ ≤
      ENNReal.ofReal ((4 / 5 : ℝ) * S + C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) *
        lam0 ^ (((p : ℝ) - 1) / 2) *
        (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0))) := by
    calc _ ≤ (∫⁻ W, (Set.Ioo 0 lam0).indicator (fun lam ↦ ENNReal.ofReal lam⁻¹)
              (wishartMinEigenvalue W) ∂μ) + ENNReal.ofReal ((4 / 5 : ℝ) * S) := htail_hi
      _ ≤ ENNReal.ofReal (C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) *
              (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0))) +
            ENNReal.ofReal ((4 / 5 : ℝ) * S) := by gcongr
      _ = _ := by rw [add_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hto := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot_enn)
    ENNReal.ofReal_ne_top).mpr htot_enn
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  refine hto.trans ?_
  have hcoeff := damped_amgm_coeff_le hp hm2
  calc (4 / 5 : ℝ) * S + C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) *
          (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0))
      = ((4 / 5 : ℝ) + C * (5 / 4 : ℝ) ^ (((p : ℝ) + 3) / 2) * lam0 ^ (((p : ℝ) - 1) / 2) / S *
          (Real.exp (-(b * lam0)) / (((p : ℝ) - 1) / 2 - b * lam0))) * S := by
        field_simp [hS.ne']
    _ ≤ (17 / 20 : ℝ) * S := mul_le_mul_of_nonneg_right hcoeff hS.le

/-- **Universal inverse smallest-eigenvalue moment bound with constant `17 / 20`.** For ALL
`k ≥ 1` and `p ≥ 2`,
`E[λ_min(W)⁻¹] ≤ (17 / 20) * (e² * (k + p) / p²)`. -/
theorem integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal {k p : ℕ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        (wishartMinEigenvalue W)⁻¹
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((k : ℝ) + p) / (p : ℝ) ^ 2) := by
  by_cases hbig : 30 ≤ p ∧ 2 * p < k
  · exact integral_inv_minEigenvalue_nonsingularWishartMeasure_le_damped hbig.1 hbig.2
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi * ((p : ℝ) + 1) := by positivity
  have hp2m1 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hpow_le_exp : ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) ^ (p + 1) ≤
      Real.exp (1 / ((p : ℝ) - 1)) := by
    have h1 : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) ≤ Real.exp (1 / ((p : ℝ) ^ 2 - 1)) := by
      have : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) = 1 / ((p : ℝ) ^ 2 - 1) + 1 := by
        field_simp [hp2m1.ne']; ring
      rw [this]; exact Real.add_one_le_exp _
    calc _ ≤ (Real.exp (1 / ((p : ℝ) ^ 2 - 1))) ^ (p + 1) := pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (((p + 1 : ℕ) : ℝ) * (1 / ((p : ℝ) ^ 2 - 1))) := (exp_natCast_mul _ _).symm
      _ = Real.exp (1 / ((p : ℝ) - 1)) := by
          congr 1; push_cast; field_simp [hp2m1.ne', show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  have hbase_le_one : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) *
      (2 * Real.pi * ((p : ℝ) + 1)) ^ (-(1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 := by
    have hpow : ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) ^ (p + 1) ≤ 2 * Real.pi * ((p : ℝ) + 1) := by
      calc _ ≤ Real.exp (1 / ((p : ℝ) - 1)) := hpow_le_exp
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one (by linarith)).mpr (by linarith))
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        _ ≤ 2 * Real.pi * ((p : ℝ) + 1) := by nlinarith [Real.pi_gt_three]
    have hr := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ ((p : ℝ) + 1)⁻¹ by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((p + 1 : ℕ) : ℝ) * ((p : ℝ) + 1)⁻¹ = 1 by push_cast; exact mul_inv_cancel₀ hp1_pos.ne',
      Real.rpow_one] at hr
    rw [neg_div, one_div, Real.rpow_neg h2pi_pos.le]
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq
      (mul_inv_cancel₀ (Real.rpow_pos_of_pos h2pi_pos _).ne')
  refine (integral_inv_minEigenvalue_nonsingularWishartMeasure_le hk hp).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases hk2p : k ≤ 2 * p
  · have hrat : (2 * (k : ℝ) + p) / (2 * ((k : ℝ) + p)) ≤ 5 / 6 := by
      have hkR : (k : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hk2p
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc _ = ((2 * (k : ℝ) + p) / (2 * ((k : ℝ) + p))) *
            ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) *
              (2 * Real.pi * ((p : ℝ) + 1)) ^ (-(1 : ℝ) / ((p : ℝ) + 1))) := by ring
      _ ≤ (5 / 6 : ℝ) * 1 := mul_le_mul hrat hbase_le_one (by positivity) (by norm_num)
      _ ≤ 17 / 20 := by norm_num
  · have hp29 : p ≤ 29 := by omega
    have hrat1 : (2 * (k : ℝ) + p) / (2 * ((k : ℝ) + p)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hbase17 : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) *
        (2 * Real.pi * ((p : ℝ) + 1)) ^ (-(1 : ℝ) / ((p : ℝ) + 1)) ≤ 17 / 20 := by
      have hpow : ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) ^ (p + 1) ≤
          (17 / 20 : ℝ) ^ (p + 1) * (2 * Real.pi * ((p : ℝ) + 1)) := by
        by_cases hp4 : 4 ≤ p
        · have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
          have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 7 / 5 := by
            have h3 : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (7 / 5 : ℝ) ^ 3 := by
              rw [← exp_natCast_mul]; norm_num
              exact Real.exp_one_lt_d9.le.trans (by norm_num)
            by_contra hlt; push Not at hlt
            have : (7 / 5 : ℝ) ^ 3 < (Real.exp (1 / 3 : ℝ)) ^ 3 :=
              pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
            linarith
          have hseq : ∀ n : ℕ, 5 ≤ n → n ≤ 30 →
              (17 / 20 : ℝ) ^ 30 * 30 ≤ (17 / 20 : ℝ) ^ n * (n : ℝ) := by
            intro n hn5 hn30
            rcases eq_or_lt_of_le hn5 with rfl | hn6
            · norm_num
            · have hmono : ∀ a b : ℕ, 6 ≤ a → a ≤ b →
                  (17 / 20 : ℝ) ^ b * (b : ℝ) ≤ (17 / 20 : ℝ) ^ a * (a : ℝ) := by
                intro a b ha hab
                induction hab with
                | refl => exact le_rfl
                | @step m ham ih =>
                  refine le_trans ?_ ih
                  rw [pow_succ]; push_cast
                  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast (ha.trans ham)
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) m]
              simpa using hmono n 30 (by omega) hn30
          have hseq_p := hseq (p + 1) (by omega) (by omega)
          have h1 : Real.exp (1 / ((p : ℝ) - 1)) ≤ Real.exp (1 / 3 : ℝ) := by
            refine Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num) ?_)
            have : (4 : ℝ) ≤ p := by exact_mod_cast hp4
            linarith
          calc _ ≤ Real.exp (1 / ((p : ℝ) - 1)) := hpow_le_exp
            _ ≤ 7 / 5 := h1.trans hexp13
            _ ≤ (2 * (314 / 100 : ℝ)) * ((17 / 20 : ℝ) ^ 30 * 30) := by norm_num
            _ ≤ (2 * Real.pi) * ((17 / 20 : ℝ) ^ (p + 1) * ((p + 1 : ℕ) : ℝ)) :=
                mul_le_mul (by linarith) hseq_p (by positivity) (by positivity)
            _ = (17 / 20 : ℝ) ^ (p + 1) * (2 * Real.pi * ((p : ℝ) + 1)) := by push_cast; ring
        · interval_cases p <;> nlinarith [Real.pi_gt_three]
      have hr := Real.rpow_le_rpow (by positivity) hpow
        (show (0 : ℝ) ≤ ((p : ℝ) + 1)⁻¹ by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) h2pi_pos.le, ← Real.rpow_natCast (17 / 20 : ℝ),
        ← Real.rpow_mul (by norm_num),
        show ((p + 1 : ℕ) : ℝ) * ((p : ℝ) + 1)⁻¹ = 1 by
          push_cast; exact mul_inv_cancel₀ hp1_pos.ne',
        Real.rpow_one, Real.rpow_one] at hr
      rw [neg_div, one_div, Real.rpow_neg h2pi_pos.le]
      calc _ ≤ ((17 / 20 : ℝ) * (2 * Real.pi * ((p : ℝ) + 1)) ^ ((p : ℝ) + 1)⁻¹) *
              ((2 * Real.pi * ((p : ℝ) + 1)) ^ ((p : ℝ) + 1)⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_right hr (by positivity)
        _ = 17 / 20 := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos h2pi_pos _).ne', mul_one]
    calc _ = ((2 * (k : ℝ) + p) / (2 * ((k : ℝ) + p))) *
            ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) *
              (2 * Real.pi * ((p : ℝ) + 1)) ^ (-(1 : ℝ) / ((p : ℝ) + 1))) := by ring
      _ ≤ 1 * (17 / 20 : ℝ) := mul_le_mul hrat1 hbase17 (by positivity) zero_le_one
      _ = 17 / 20 := one_mul _

/-- **One-dimensional non-vacuity witness** (`k = 1`, `p ≥ 2`): `wishartMinEigenvalue W` is the
single entry `W 0 0`, the inverse-trace expectation equals `1 / (p - 1)`, and the standard
1-dimensional Wishart law matches `chiSquaredMeasure (1 + p)` under `symmetricFinOneEquiv`. -/
theorem wishartSpectralTail_witness_finOne {p : ℕ} (hp : 2 ≤ p) :
    (∀ W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
        wishartMinEigenvalue W = (W : Matrix (Fin 1) (Fin 1) ℝ) 0 0) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
          (W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace
          ∂nonsingularWishartMeasure ((1 : ℝ) + p) 1 = 1 / ((p : ℝ) - 1)) ∧
      (nonsingularWishartMeasure ((1 : ℝ) + p) (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
          symmetricFinOneEquiv = Probability.chiSquaredMeasure ((1 : ℝ) + p) := by
  refine ⟨wishartMinEigenvalue_finOne, ?_, ?_⟩
  · simpa using integral_trace_inv_nonsingularWishartMeasure_one 1 hp
  · have h := map_symmetricFinOneEquiv_nonsingularWishartMeasure (n := (1 : ℝ) + p)
      (by positivity) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp)
    simpa [one_mul] using h

end MinEigenvalueTail

end TauCeti.Probability
