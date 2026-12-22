module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Bridges and Large-Argument Hankel Asymptotics for `Y_0`, `H_0^{(1)}`, and `H_0^{(2)}`

This module connects the real integer-order Weber–Bessel and Hankel functions from
`PlanarElasticScattering.CylindricalWave.WeberBessel` with the general complex-order functions
from `CylinderFunction.Hankel`, establishes order-`0` differentiability and `O(x⁻¹)` derivative
decay of Watson's complex Hankel amplitude `Complex.hankelAmplitude`, derives `O(x^{-(3/2)})`
leading large-argument asymptotics for `J_0`, `Y_0`, `H_0^{(1)}`, and `H_0^{(2)}`, and proves the
2D shifted outgoing/incoming Green kernel far-field expansion on `EuclideanSpace ℝ (Fin 2)`:

1. **Integer-order bridges**: relating `Real.besselYInt` to the order derivatives of
   `Real.besselJ` and proving `Complex.besselY (n : ℂ) (x : ℂ) = Real.besselYInt n x`,
   `Complex.hankelH1 (n : ℂ) (x : ℂ) = Complex.hankelH1Int n x`, and
   `Complex.hankelH2 (n : ℂ) (x : ℂ) = Complex.hankelH2Int n x` for `n : ℤ` and `0 < x`.
2. **Order derivative of Watson's amplitude**: splitting off the Gamma integral gives
   `Complex.hankelAmplitude ν x = 1 + Γ(ν + 1 / 2)⁻¹ ∫_0^∞ F(ν, u) du`, allowing dominated
   differentiation under the integral sign wrt `ν` at `ν = 0` with `‖∂_ν A_0(x)‖ ≤ C / x`.
3. **`O(x^{-(3/2)})` asymptotics**: differentiating `J_ν(x)` at `ν = 0` gives the sine
   asymptotic of `Y_0(x)` and hence the exponential asymptotics of `H_0^{(1)}(x)`, `H_0^{(2)}(x)`,
   and `(i / 4) H_0^{(2)}(x)`.
4. **2D shifted Green kernel far-field expansion**: for `‖θ‖ = 1` and `‖r‖ ≤ rMax`, expanding
   `‖R • θ - r‖` yields the `O(R^{-(3/2)})` uniform error estimate between
   `(i / 4) H_0^{(2)}(k ‖R • θ - r‖)` and
   `((-1 + i) / (4 √(k π R))) exp (-i k R) exp (i k ⟨θ, r⟩)`.

## Main declarations

* `Real.besselYInt_natCast_eq_div_pi_mul_deriv_order`,
  `Real.besselYInt_zero_eq_two_div_pi_mul_deriv_order`, `Complex.besselY_intCast_ofReal`,
  `Complex.hankelH1_intCast_ofReal`, `Complex.hankelH2_intCast_ofReal`.
* `Complex.differentiableAt_hankelAmplitude_order_zero`,
  `Complex.exists_norm_deriv_hankelAmplitude_order_zero_le`.
* `Real.exists_abs_besselJ_zero_sub_cos_le`, `Real.exists_abs_besselYInt_zero_sub_sin_le`,
  `Complex.exists_norm_hankelH1Int_zero_sub_le`, `Complex.exists_norm_hankelH2Int_zero_sub_le`,
  `Complex.exists_norm_quarter_I_mul_hankelH2Int_zero_sub_le`,
  `Complex.exists_norm_quarter_I_mul_hankelH2_zero_sub_le`.
* `Complex.exists_norm_quarter_I_mul_hankelH2Int_zero_norm_sub_le`,
  `Complex.exists_norm_quarter_I_mul_hankelH2_zero_norm_sub_le`.

## References

* Won-Kwang Park, *Application and analysis of MUSIC algorithm for anomaly detection in
  microwave imaging without a switching device*, arXiv:2306.14555 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Nat Real RealInnerProductSpace Topology

/-! ### Integer-order bridges between `WeberBessel` and `CylinderFunction.Hankel` -/

namespace Real

/-- Order-derivative formula for `Real.besselYInt m x` (`m : ℕ`, `0 < x`):
`Y_m(x) = π⁻¹ (∂_ν J_ν(x)|_{ν = m} + (-1)^m ∂_ν J_ν(x)|_{ν = -m})`. -/
theorem besselYInt_natCast_eq_div_pi_mul_deriv_order (m : ℕ) {x : ℝ} (hx : 0 < x) :
    besselYInt (m : ℤ) x =
      π⁻¹ * (deriv (fun ν : ℝ ↦ besselJ ν x) m +
        (-1 : ℝ) ^ m * deriv (fun ν : ℝ ↦ besselJ ν x) (-(m : ℝ))) := by
  have h1 := hasSum_deriv_order_besselJ_natCast hx m
  have h2 := hasSum_deriv_order_besselJ_neg_natCast hx m
  have hsum := h1.add h2
  have hrhs : HasSum (fun j : ℕ ↦
      (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + m) / ((j.factorial : ℝ) * (j + m).factorial) *
        (log (x / 2) + eulerMascheroniConstant - harmonic (j + m)) +
      (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + m) / ((j.factorial : ℝ) * (j + m).factorial) *
        (log (x / 2) + eulerMascheroniConstant - harmonic j))
      (2 * (log (x / 2) + eulerMascheroniConstant) * besselJ (m : ℝ) x -
        besselYSeriesNat m x) := by
    have hJ := (hasSum_besselJ_natCast m x).mul_left (2 * (log (x / 2) + eulerMascheroniConstant))
    have hY := hasSum_besselYSeriesNat m x
    refine (hJ.sub hY).congr_fun fun j ↦ ?_
    ring
  have heq := hsum.unique hrhs
  have hsing : ∑ j ∈ Finset.range m,
      ((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - m) =
      besselYSingularNat m x := by
    simp [besselYSingularNat_def]
  rw [hsing] at heq
  rw [besselYInt_natCast_of_pos m hx]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi]
  linarith

/-- Order-zero derivative identity `Y_0(x) = (2 / π) * ∂_ν J_ν(x)|_{ν = 0}` for `0 < x`. -/
theorem besselYInt_zero_eq_two_div_pi_mul_deriv_order {x : ℝ} (hx : 0 < x) :
    besselYInt 0 x = 2 / π * deriv (fun ν : ℝ ↦ besselJ ν x) 0 := by
  have h := besselYInt_natCast_eq_div_pi_mul_deriv_order 0 hx
  simp only [Nat.cast_zero, neg_zero, pow_zero, one_mul, ← two_mul] at h
  rw [h]; ring

end Real

namespace Complex

/-- Bridge `Complex.besselY (n : ℂ) (x : ℂ) = Real.besselYInt n x` for `n : ℤ` and `0 ≤ x`. -/
theorem besselY_intCast_ofReal (n : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    besselY (n : ℂ) (x : ℂ) = (Real.besselYInt n x : ℂ) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
  have hnat : ∀ m : ℕ, besselY (m : ℂ) (x : ℂ) = (Real.besselYInt (m : ℤ) x : ℂ) := fun m ↦ by
    rw [show (m : ℂ) = ((m : ℤ) : ℂ) from (Int.cast_natCast m).symm,
      besselY_intCast (m : ℤ) hx0, Int.cast_natCast,
      Real.besselYInt_natCast_eq_div_pi_mul_deriv_order m hx_pos,
      show (m : ℂ) = ((m : ℝ) : ℂ) from (ofReal_natCast m).symm,
      ← ofReal_neg (m : ℝ),
      ← Real.deriv_besselJ_order_ofReal hx_pos (m : ℝ),
      ← Real.deriv_besselJ_order_ofReal hx_pos (-(m : ℝ))]
    push_cast
    rw [zpow_natCast]
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · rw [besselY_neg_int (m : ℤ) (x : ℂ), Real.besselYInt_neg_int (m : ℤ) x,
      Int.cast_natCast, hnat m]
    push_cast
    rfl

/-- Bridge `Complex.hankelH1 (n : ℂ) (x : ℂ) = Complex.hankelH1Int n x` for `n : ℤ` and `0 < x`. -/
theorem hankelH1_intCast_ofReal (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH1 (n : ℂ) (x : ℂ) = hankelH1Int n x := by
  rw [hankelH1_eq (n : ℂ) (ofReal_ne_zero.mpr hx.ne'), hankelH1Int_def,
    ← Real.ofReal_besselJ_intCast, besselY_intCast_ofReal n hx.le]

/-- Bridge `Complex.hankelH2 (n : ℂ) (x : ℂ) = Complex.hankelH2Int n x` for `n : ℤ` and `0 < x`. -/
theorem hankelH2_intCast_ofReal (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH2 (n : ℂ) (x : ℂ) = hankelH2Int n x := by
  rw [hankelH2_eq (n : ℂ) (ofReal_ne_zero.mpr hx.ne'), hankelH2Int_def,
    ← Real.ofReal_besselJ_intCast, besselY_intCast_ofReal n hx.le]

/-! ### Order derivative of Watson's `Complex.hankelAmplitude` at `ν = 0` -/

private lemma one_add_I_mul_mem_slitPlane (y : ℝ) :
    (1 : ℂ) + I * (y : ℂ) ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  simp only [add_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    add_zero, zero_lt_one]

private lemma one_add_I_mul_div_mem_slitPlane (x u : ℝ) :
    (1 : ℂ) + I * (u : ℂ) / (2 * (x : ℂ)) ∈ slitPlane := by
  by_cases hx : x = 0
  · subst hx; simp [slitPlane]
  rw [show (1 : ℂ) + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by
    push_cast; ring]
  exact one_add_I_mul_mem_slitPlane (u / (2 * x))

private lemma norm_one_add_I_mul_cpow_sub_one_le {y α : ℝ} (hy : 0 ≤ y) (hα0 : -1 ≤ α)
    (hα1 : α ≤ 0) :
    ‖(1 + I * (y : ℂ)) ^ (α : ℂ) - 1‖ ≤ y := by
  let f : ℝ → ℂ := fun t ↦ (1 + I * (t : ℂ)) ^ (α : ℂ)
  have hf0 : f 0 = 1 := by simp [f]
  have hf_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt f (I * (α : ℂ) * (1 + I * (t : ℂ)) ^ ((α - 1 : ℝ) : ℂ)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + I * (s : ℂ)) I t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
        ((hasDerivAt_id' t).ofReal_comp)
      simpa using (h0.const_mul I).const_add (1 : ℂ)
    have hmem : (1 : ℂ) + I * (t : ℂ) ∈ slitPlane := one_add_I_mul_mem_slitPlane t
    have hcp := (Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ)) hmem).hasDerivAt.scomp t hlin
    exact hcp.congr_deriv (by push_cast; ring)
  have hbd : ∀ t ∈ Icc (0 : ℝ) y,
      ‖I * (α : ℂ) * (1 + I * (t : ℂ)) ^ ((α - 1 : ℝ) : ℂ)‖ ≤ 1 := by
    intro t ht
    have hne : (1 : ℂ) + I * (t : ℂ) ≠ 0 := slitPlane_ne_zero (one_add_I_mul_mem_slitPlane t)
    have hnorm1 : 1 ≤ ‖(1 : ℂ) + I * (t : ℂ)‖ := by simpa using abs_re_le_norm (1 + I * (t : ℂ))
    have hpow : ‖(1 + I * (t : ℂ)) ^ ((α - 1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_cpow_of_ne_zero hne]
      simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hnorm1 (by linarith)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    calc |α| * ‖(1 + I * (t : ℂ)) ^ ((α - 1 : ℝ) : ℂ)‖
        ≤ 1 * 1 := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hpow
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
    (fun t ht ↦ (hf_deriv t ht.1).hasDerivWithinAt)
    (fun t ht ↦ hbd t (Ico_subset_Icc_self ht)) y ⟨hy, le_rfl⟩
  simpa [hf0, f] using hmvt

private lemma norm_one_add_I_mul_cpow_le_one {y α : ℝ} (hα : α ≤ 0) :
    ‖(1 + I * (y : ℂ)) ^ (α : ℂ)‖ ≤ 1 := by
  have hne : (1 : ℂ) + I * (y : ℂ) ≠ 0 := slitPlane_ne_zero (one_add_I_mul_mem_slitPlane y)
  have hnorm1 : 1 ≤ ‖(1 : ℂ) + I * (y : ℂ)‖ := by simpa using abs_re_le_norm (1 + I * (y : ℂ))
  rw [norm_cpow_of_ne_zero hne]
  simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos hnorm1 hα

private lemma norm_log_one_add_I_mul_le {y : ℝ} (hy : 0 ≤ y) :
    ‖log (1 + I * (y : ℂ))‖ ≤ y := by
  let f : ℝ → ℂ := fun t ↦ log (1 + I * (t : ℂ))
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (I / (1 + I * (t : ℂ))) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + I * (s : ℂ)) I t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := ((hasDerivAt_id' t).ofReal_comp)
      simpa using (h0.const_mul I).const_add (1 : ℂ)
    have hmem : (1 : ℂ) + I * (t : ℂ) ∈ slitPlane := one_add_I_mul_mem_slitPlane t
    exact (_root_.HasDerivAt.clog_real hlin hmem).congr_deriv (by ring)
  have hbd : ∀ t ∈ Icc (0 : ℝ) y, ‖I / (1 + I * (t : ℂ))‖ ≤ 1 := by
    intro t _
    have hnorm1 : 1 ≤ ‖(1 : ℂ) + I * (t : ℂ)‖ := by simpa using abs_re_le_norm (1 + I * (t : ℂ))
    rw [norm_div, norm_I]
    exact div_le_one_of_le₀ hnorm1 (norm_nonneg _)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
    (fun t _ ↦ (hf_deriv t).hasDerivWithinAt)
    (fun t ht ↦ hbd t (Ico_subset_Icc_self ht)) y ⟨hy, le_rfl⟩
  simpa [hf0, f] using hmvt

private def watsonDiffIntegrand (x ν u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
    ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) - 1)

private def watsonDiffIntegrandDeriv (x ν u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
    (log (u : ℂ) * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) - 1) +
      (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) *
        log (1 + I * (u : ℂ) / (2 * (x : ℂ))))

private lemma integrableOn_exp_neg_mul_rpow_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := s + 1) (by linarith)
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [add_sub_cancel_right]

private lemma integrableOn_watsonDiffIntegrand {x : ℝ} (hx : 0 < x) {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (watsonDiffIntegrand x ν) (Ioi 0) := by
  have h1 := hankelAmplitudeIntegrable_of_pos hν hx
  rw [hankelAmplitudeIntegrable_def] at h1
  have h2 : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)))
      (Ioi 0) := by
    have hr := (integrableOn_exp_neg_mul_rpow_Ioi (s := ν - 1 / 2) (by linarith)).ofReal (𝕜 := ℂ)
    refine hr.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    simp only [RCLike.ofReal_eq_complex_ofReal, ofReal_mul]
    rw [show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hu.le]
  refine (h1.sub h2).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply, watsonDiffIntegrand]
  ring

private lemma hankelAmplitude_eq_one_add {x : ℝ} (hx : 0 < x) {ν : ℝ} (hν : -1 / 2 < ν) :
    hankelAmplitude ν x =
      1 + ((Real.Gamma (ν + 1 / 2))⁻¹ : ℂ) * ∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x ν u := by
  have h2 : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)))
      (Ioi 0) := by
    have hr := (integrableOn_exp_neg_mul_rpow_Ioi (s := ν - 1 / 2) (by linarith)).ofReal (𝕜 := ℂ)
    refine hr.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    simp only [RCLike.ofReal_eq_complex_ofReal, ofReal_mul]
    rw [show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hu.le]
  have hsplit : IntegrableOn (watsonDiffIntegrand x ν) (Ioi 0) :=
    integrableOn_watsonDiffIntegrand hx hν
  have heq : (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)) =
      fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) +
        watsonDiffIntegrand x ν u := by
    ext u; dsimp only [watsonDiffIntegrand]; ring
  have hgam_int : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) =
      (Real.Gamma (ν + 1 / 2) : ℂ) := by
    have hc : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) =
        ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * u ^ (ν - 1 / 2) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [ofReal_mul, show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow hu.le]
    rw [hc, integral_complex_ofReal,
      Real.Gamma_eq_integral (s := ν + 1 / 2) (by linarith)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    congr 2; ring
  have hgam_real : Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  have hGne : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hankelAmplitude_def, heq, integral_add h2 hsplit, mul_add, hgam_real, hgam_int,
    inv_mul_cancel₀ hGne, ← ofReal_inv]

private lemma norm_watsonDiffIntegrandDeriv_le {x : ℝ} (hx : 0 < x) {ν u : ℝ}
    (hν : ν ∈ ball (0 : ℝ) (1 / 4)) (hu : 0 < u) :
    ‖watsonDiffIntegrandDeriv x ν u‖ ≤
      (1 / (2 * x)) * (Real.exp (-u) * (5 + u + u ^ 2)) := by
  have hν_abs : |ν| < 1 / 4 := by simpa [mem_ball, dist_zero_right] using hν
  have hν_lo : (-1 / 4 : ℝ) < ν := by linarith [(abs_lt.mp hν_abs).1]
  have hν_hi : ν < 1 / 4 := (abs_lt.mp hν_abs).2
  have hα_lo : -1 ≤ ν - 1 / 2 := by linarith
  have hα_hi : ν - 1 / 2 ≤ 0 := by linarith
  have harg_eq : 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) := by
    push_cast; ring
  have hcpow_eq : ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hsub1 : ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) - 1‖ ≤ u / (2 * x) := by
    rw [harg_eq, hcpow_eq]
    exact norm_one_add_I_mul_cpow_sub_one_le (by positivity) hα_lo hα_hi
  have hpow1 : ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)‖ ≤ 1 := by
    rw [harg_eq, hcpow_eq]
    exact norm_one_add_I_mul_cpow_le_one hα_hi
  have hlog1 : ‖log (1 + I * (u : ℂ) / (2 * (x : ℂ)))‖ ≤ u / (2 * x) := by
    rw [harg_eq]
    exact norm_log_one_add_I_mul_le (by positivity)
  have hlog_u : log (u : ℂ) = (Real.log u : ℂ) := (ofReal_log hu.le).symm
  have hupow : ‖(u : ℂ) ^ ((ν : ℂ) - 1 / 2)‖ = u ^ (ν - 1 / 2) := by
    rw [hcpow_eq, ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hu _)]
  have hsum_le :
      ‖log (u : ℂ) * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) - 1) +
        (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) *
          log (1 + I * (u : ℂ) / (2 * (x : ℂ)))‖ ≤
        (|Real.log u| + 1) * (u / (2 * x)) := by
    calc ‖log (u : ℂ) * _ + _ * log (1 + I * (u : ℂ) / (2 * (x : ℂ)))‖
        ≤ ‖log (u : ℂ)‖ * ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) - 1‖ +
            ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)‖ *
              ‖log (1 + I * (u : ℂ) / (2 * (x : ℂ)))‖ := by
          simpa [norm_mul] using norm_add_le
            (log (u : ℂ) * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) - 1))
            ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) *
              log (1 + I * (u : ℂ) / (2 * (x : ℂ))))
      _ ≤ |Real.log u| * (u / (2 * x)) + 1 * (u / (2 * x)) := by
          rw [hlog_u, norm_real, Real.norm_eq_abs]
          gcongr
      _ = (|Real.log u| + 1) * (u / (2 * x)) := by ring
  have hpow_comb : u ^ (ν - 1 / 2) * u = u ^ (ν + 1 / 2) := by
    nth_rw 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    congr 1; ring
  have hpoly : u ^ (ν + 1 / 2) * (|Real.log u| + 1) ≤ 5 + u + u ^ 2 := by
    by_cases hu1 : u ≤ 1
    · have hlog_neg : |Real.log u| = -Real.log u :=
        abs_of_nonpos (Real.log_nonpos hu.le hu1)
      have hlog_inv : Real.log (u ^ (-(1 / 4 : ℝ))) ≤ u ^ (-(1 / 4 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
      have hq : Real.log (u ^ (-(1 / 4 : ℝ))) = -(1 / 4 : ℝ) * Real.log u := by
        rw [Real.log_rpow hu]
      have hu14_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
      have hu14_le : u ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num)
      have hprod : u ^ (1 / 4 : ℝ) * |Real.log u| ≤ 4 := by
        have h1 : u ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)) = 1 := by
          rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
        rw [hlog_neg]
        nlinarith [hq, hlog_inv]
      have hnu_le : u ^ (ν + 1 / 2) ≤ u ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
      have hnu_le1 : u ^ (ν + 1 / 2) ≤ 1 := Real.rpow_le_one hu.le hu1 (by linarith)
      calc u ^ (ν + 1 / 2) * (|Real.log u| + 1)
          = u ^ (ν + 1 / 2) * |Real.log u| + u ^ (ν + 1 / 2) := by ring
        _ ≤ u ^ (1 / 4 : ℝ) * |Real.log u| + 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hnu_le (abs_nonneg _)) hnu_le1
        _ ≤ 4 + 1 := by linarith
        _ ≤ 5 + u + u ^ 2 := by nlinarith [hu, sq_nonneg u]
    · push Not at hu1
      have hlog_pos : |Real.log u| = Real.log u := abs_of_nonneg (Real.log_nonneg hu1.le)
      have hlog_u_le : |Real.log u| ≤ u := by
        rw [hlog_pos]; linarith [Real.log_le_sub_one_of_pos hu]
      have hnu_le : u ^ (ν + 1 / 2) ≤ u := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith : ν + 1 / 2 ≤ 1)
      calc u ^ (ν + 1 / 2) * (|Real.log u| + 1)
          ≤ u * (u + 1) := mul_le_mul hnu_le (by linarith) (by positivity) hu.le
        _ ≤ 5 + u + u ^ 2 := by linarith
  dsimp only [watsonDiffIntegrandDeriv]
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hupow]
  calc Real.exp (-u) * u ^ (ν - 1 / 2) *
        ‖log (u : ℂ) * _ + _ * log (1 + I * (u : ℂ) / (2 * (x : ℂ)))‖
      ≤ Real.exp (-u) * u ^ (ν - 1 / 2) * ((|Real.log u| + 1) * (u / (2 * x))) := by gcongr
    _ = (1 / (2 * x)) * (Real.exp (-u) * (u ^ (ν + 1 / 2) * (|Real.log u| + 1))) := by
        linear_combination (1 / (2 * x)) * Real.exp (-u) * (|Real.log u| + 1) * hpow_comb
    _ ≤ (1 / (2 * x)) * (Real.exp (-u) * (5 + u + u ^ 2)) := by gcongr

private lemma hasDerivAt_watsonDiffIntegrand {x ν u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ watsonDiffIntegrand x t u) (watsonDiffIntegrandDeriv x ν u) ν := by
  have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hwC : 1 + I * (u : ℂ) / (2 * (x : ℂ)) ≠ 0 :=
    slitPlane_ne_zero (one_add_I_mul_div_mem_slitPlane x u)
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - 1 / 2) (1 : ℂ) ν := by
    simpa using ((hasDerivAt_id' ν).ofReal_comp).sub_const (1 / 2 : ℂ)
  have hupow : HasDerivAt (fun t : ℝ ↦ (u : ℂ) ^ ((t : ℂ) - 1 / 2))
      ((u : ℂ) ^ ((ν : ℂ) - 1 / 2) * log (u : ℂ)) ν := by
    have h := ((hasStrictDerivAt_const_cpow (Or.inl huC)).hasDerivAt.scomp ν hlin)
    exact h.congr_deriv (by simp)
  have hwpow : HasDerivAt (fun t : ℝ ↦ (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((t : ℂ) - 1 / 2) - 1)
      ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) *
        log (1 + I * (u : ℂ) / (2 * (x : ℂ)))) ν := by
    have h := (((hasStrictDerivAt_const_cpow (Or.inl hwC)).hasDerivAt.scomp ν hlin).sub_const
      (1 : ℂ))
    exact h.congr_deriv (by simp)
  refine ((hupow.mul hwpow).const_mul (Real.exp (-u) : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [watsonDiffIntegrand, mul_assoc]) |>.congr_deriv ?_
  dsimp only [watsonDiffIntegrandDeriv]
  ring

private lemma differentiableAt_and_bound_watsonDiffIntegral {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun ν : ℝ ↦ ∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x ν u)
      (∫ u in Ioi (0 : ℝ), watsonDiffIntegrandDeriv x 0 u) 0 ∧
      ‖∫ u in Ioi (0 : ℝ), watsonDiffIntegrandDeriv x 0 u‖ ≤
        (1 / (2 * x)) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (5 + u + u ^ 2) := by
  let bound : ℝ → ℝ := fun u ↦ (1 / (2 * x)) * (Real.exp (-u) * (5 + u + u ^ 2))
  have hint_poly : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (5 + u + u ^ 2)) (Ioi 0) := by
    have h0 := (integrableOn_exp_neg_mul_rpow_Ioi (s := 0) (by norm_num)).const_mul 5
    have h1 := integrableOn_exp_neg_mul_rpow_Ioi (s := 1) (by norm_num)
    have h2 := integrableOn_exp_neg_mul_rpow_Ioi (s := 2) (by norm_num)
    refine IntegrableOn.congr_fun ((h0.add h1).add h2) (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two, mul_one, Pi.add_apply]
    ring
  have hbound_int : IntegrableOn bound (Ioi 0) := hint_poly.const_mul (1 / (2 * x))
  have hF_meas : ∀ᶠ ν in 𝓝 (0 : ℝ), AEStronglyMeasurable (watsonDiffIntegrand x ν)
      (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with ν hν
    have hν' : -1 / 2 < ν := by
      have h := (abs_lt.mp (by simpa [mem_ball, dist_zero_right] using hν)).1
      linarith
    exact (integrableOn_watsonDiffIntegrand hx hν').aestronglyMeasurable
  have hF0_int : IntegrableOn (watsonDiffIntegrand x 0) (Ioi 0) :=
    integrableOn_watsonDiffIntegrand hx (by norm_num)
  have hF'_meas :
      AEStronglyMeasurable (watsonDiffIntegrandDeriv x 0) (volume.restrict (Ioi 0)) := by
    let g : ℝ → ℂ := fun t ↦ 1 + I * (t : ℂ) / (2 * (x : ℂ))
    have hg_cont : Continuous g := by fun_prop
    have hcont : ContinuousOn (watsonDiffIntegrandDeriv x 0) (Ioi 0) := by
      refine ContinuousOn.mul ?_ ?_
      · refine (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
          ?_
        intro u (hu : 0 < u)
        exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
          continuous_ofReal.continuousAt).continuousWithinAt
      · refine ContinuousOn.add ?_ ?_
        · refine ContinuousOn.mul ?_ ?_
          · exact fun u (hu : 0 < u) ↦
              ((_root_.continuousAt_clog (ofReal_mem_slitPlane.mpr hu)).comp
                continuous_ofReal.continuousAt).continuousWithinAt
          · refine ContinuousOn.sub ?_ continuousOn_const
            intro u _
            exact (ContinuousAt.cpow (f := g) hg_cont.continuousAt continuousAt_const
              (one_add_I_mul_div_mem_slitPlane x u)).continuousWithinAt
        · refine ContinuousOn.mul ?_ ?_
          · intro u _
            exact (ContinuousAt.cpow (f := g) hg_cont.continuousAt continuousAt_const
              (one_add_I_mul_div_mem_slitPlane x u)).continuousWithinAt
          · intro u _
            exact (ContinuousAt.clog (f := g) hg_cont.continuousAt
              (one_add_I_mul_div_mem_slitPlane x u)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := ball (0 : ℝ) (1 / 4))
    (F := fun ν u ↦ watsonDiffIntegrand x ν u) (F' := fun ν u ↦ watsonDiffIntegrandDeriv x ν u)
    (bound := bound) (ball_mem_nhds 0 (by norm_num)) hF_meas hF0_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu ν hν
      exact norm_watsonDiffIntegrandDeriv_le hx hν hu)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu ν _
      exact hasDerivAt_watsonDiffIntegrand hu)
  refine ⟨hmain.2, ?_⟩
  calc ‖∫ u in Ioi (0 : ℝ), watsonDiffIntegrandDeriv x 0 u‖
      ≤ ∫ u in Ioi (0 : ℝ), ‖watsonDiffIntegrandDeriv x 0 u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), bound u :=
        setIntegral_mono_on hmain.1.norm hbound_int measurableSet_Ioi
          fun u hu ↦ norm_watsonDiffIntegrandDeriv_le hx (mem_ball_self (by norm_num)) hu
    _ = (1 / (2 * x)) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (5 + u + u ^ 2) := by
        dsimp [bound]; rw [integral_const_mul]

/-- Differentiability of `ν ↦ Complex.hankelAmplitude ν x` with respect to real order `ν` at `ν = 0`
for any `0 < x`. -/
theorem differentiableAt_hankelAmplitude_order_zero {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (fun ν : ℝ ↦ hankelAmplitude ν x) 0 := by
  have hd_gam : HasDerivAt (fun ν : ℝ ↦ (Gamma ((ν : ℂ) + 1 / 2))⁻¹)
      (deriv (fun s : ℂ ↦ (Gamma s)⁻¹) (1 / 2)) 0 := by
    have h0 : HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹)
        (deriv (fun s : ℂ ↦ (Gamma s)⁻¹) (1 / 2)) (((0 : ℝ) : ℂ) + 1 / 2) := by
      simpa using (differentiable_one_div_Gamma (1 / 2 : ℂ)).hasDerivAt
    have hline : HasDerivAt (fun ν : ℝ ↦ (ν : ℂ) + 1 / 2) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).add_const (1 / 2 : ℂ)
    exact (h0.scomp 0 hline).congr_deriv (one_smul ℂ _)
  have hd_gamR : HasDerivAt (fun ν : ℝ ↦ ((Real.Gamma (ν + 1 / 2))⁻¹ : ℂ))
      (deriv (fun s : ℂ ↦ (Gamma s)⁻¹) (1 / 2)) 0 := by
    refine hd_gam.congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ ?_)
    dsimp only
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  have hd_int := (differentiableAt_and_bound_watsonDiffIntegral hx).1
  have hev : (fun ν : ℝ ↦ hankelAmplitude ν x) =ᶠ[𝓝 (0 : ℝ)]
      fun ν : ℝ ↦ 1 + ((Real.Gamma (ν + 1 / 2))⁻¹ : ℂ) *
        ∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x ν u := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with ν hν
    have hν' : -1 / 2 < ν := by
      have h := (abs_lt.mp (by simpa [mem_ball, dist_zero_right] using hν)).1
      linarith
    exact hankelAmplitude_eq_one_add hx hν'
  exact (((hd_gamR.mul hd_int).const_add (1 : ℂ)).congr_of_eventuallyEq hev).differentiableAt

/-- Uniform `O(x⁻¹)` bound on the `ν = 0` order derivative of Watson's amplitude `hankelAmplitude`
for all `0 < x`. -/
theorem exists_norm_deriv_hankelAmplitude_order_zero_le :
    ∃ C ≥ 0, ∀ x : ℝ, 0 < x → ‖deriv (fun ν : ℝ ↦ hankelAmplitude ν x) 0‖ ≤ C / x := by
  let I₀ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 / 2 : ℝ)
  let I₁ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (5 + u + u ^ 2)
  have hI₀_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 / 2 : ℝ)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow_Ioi (by norm_num)
  have hI₀_nonneg : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by
    positivity
  have hI₁_nonneg : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by
    positivity
  let dG : ℂ := deriv (fun s : ℂ ↦ (Gamma s)⁻¹) (1 / 2)
  let G0 : ℂ := ((Real.Gamma (1 / 2))⁻¹ : ℂ)
  let C : ℝ := ‖dG‖ * (I₀ / 2) + ‖G0‖ * (I₁ / 2)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hd_gam : HasDerivAt (fun ν : ℝ ↦ ((Real.Gamma (ν + 1 / 2))⁻¹ : ℂ)) dG 0 := by
    have h0 : HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) dG (((0 : ℝ) : ℂ) + 1 / 2) := by
      simpa [dG] using (differentiable_one_div_Gamma (1 / 2 : ℂ)).hasDerivAt
    have hline : HasDerivAt (fun ν : ℝ ↦ (ν : ℂ) + 1 / 2) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).add_const (1 / 2 : ℂ)
    refine ((h0.scomp 0 hline).congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ ?_)).congr_deriv
      (one_smul ℂ dG)
    dsimp only [Function.comp_apply]
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  obtain ⟨hd_int, hbd_int⟩ := differentiableAt_and_bound_watsonDiffIntegral hx
  have hev : (fun ν : ℝ ↦ hankelAmplitude ν x) =ᶠ[𝓝 (0 : ℝ)]
      fun ν : ℝ ↦ 1 + ((Real.Gamma (ν + 1 / 2))⁻¹ : ℂ) *
        ∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x ν u := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with ν hν
    have hν' : -1 / 2 < ν := by
      have h := (abs_lt.mp (by simpa [mem_ball, dist_zero_right] using hν)).1
      linarith
    exact hankelAmplitude_eq_one_add hx hν'
  have hd_amp : HasDerivAt (fun ν : ℝ ↦ hankelAmplitude ν x)
      (dG * (∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x 0 u) +
        G0 * (∫ u in Ioi (0 : ℝ), watsonDiffIntegrandDeriv x 0 u)) 0 := by
    refine (((hd_gam.mul hd_int).const_add (1 : ℂ)).congr_of_eventuallyEq hev).congr_deriv ?_
    simp [G0]
  have hbd_zero : ‖∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x 0 u‖ ≤ (1 / (2 * x)) * I₀ := by
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        ‖watsonDiffIntegrand x 0 u‖ ≤ (1 / (2 * x)) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) := by
      intro u (hu : 0 < u)
      dsimp only [watsonDiffIntegrand]
      have harg_eq : 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) := by
        push_cast; ring
      have hcpow_eq : (((0 : ℝ) : ℂ) - 1 / 2) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
      have hupow : ‖(u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2)‖ = u ^ (-1 / 2 : ℝ) := by
        rw [hcpow_eq, ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hu _)]
      have hsub1 : ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (((0 : ℝ) : ℂ) - 1 / 2) - 1‖ ≤
          u / (2 * x) := by
        rw [harg_eq, hcpow_eq]
        exact norm_one_add_I_mul_cpow_sub_one_le (by positivity) (by norm_num) (by norm_num)
      have hpow_comb : u ^ (-1 / 2 : ℝ) * u = u ^ (1 / 2 : ℝ) := by
        nth_rw 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu]
        congr 1; norm_num
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hupow]
      calc Real.exp (-u) * u ^ (-1 / 2 : ℝ) *
            ‖(1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (((0 : ℝ) : ℂ) - 1 / 2) - 1‖
          ≤ Real.exp (-u) * u ^ (-1 / 2 : ℝ) * (u / (2 * x)) := by gcongr
        _ = (1 / (2 * x)) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) := by
            linear_combination (1 / (2 * x)) * Real.exp (-u) * hpow_comb
    calc ‖∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x 0 u‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖watsonDiffIntegrand x 0 u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), (1 / (2 * x)) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) :=
          setIntegral_mono_on (integrableOn_watsonDiffIntegrand hx (by norm_num)).norm
            (hI₀_int.const_mul _) measurableSet_Ioi hpt
      _ = (1 / (2 * x)) * I₀ := by rw [integral_const_mul]
  rw [hd_amp.deriv]
  calc ‖dG * (∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x 0 u) +
          G0 * (∫ u in Ioi (0 : ℝ), watsonDiffIntegrandDeriv x 0 u)‖
      ≤ ‖dG‖ * ‖∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x 0 u‖ +
          ‖G0‖ * ‖∫ u in Ioi (0 : ℝ), watsonDiffIntegrandDeriv x 0 u‖ := by
        simpa [norm_mul] using norm_add_le
          (dG * (∫ u in Ioi (0 : ℝ), watsonDiffIntegrand x 0 u))
          (G0 * (∫ u in Ioi (0 : ℝ), watsonDiffIntegrandDeriv x 0 u))
    _ ≤ ‖dG‖ * ((1 / (2 * x)) * I₀) + ‖G0‖ * ((1 / (2 * x)) * I₁) := by gcongr
    _ = C / x := by simp only [C]; ring

end Complex

/-! ### Order-zero `O(x^{-(3/2)})` asymptotics of `J_0`, `Y_0`, `H_0^{(1)}`, and `H_0^{(2)}` -/

private lemma sqrt_two_div_pi_mul_eq (x : ℝ) (hx : 0 < x) :
    Real.sqrt (2 / (Real.pi * x)) = Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
  rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx.le]

namespace Real

/-- **Large-argument asymptotic of `Real.besselJ 0 x`**:
`|J_0(x) - √(2 / (π x)) cos(x - π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ))` for `1 ≤ x`. -/
theorem exists_abs_besselJ_zero_sub_cos_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ 0 x - sqrt (2 / (π * x)) * cos (x - π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_hankelAmplitude_sub_sum_le (ν := 0) (by norm_num) 1
  refine ⟨sqrt (2 / π) * C, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hcos_eq : sqrt (2 / (π * x)) * cos (x - π / 4) =
      sqrt (2 / (π * x)) *
        (Complex.exp (Complex.I * (hankelPhase 0 x : ℂ)) * 1).re := by
    rw [hankelPhase_def, zero_mul, zero_div, sub_zero, mul_one,
      show Complex.I * ((x - π / 4 : ℝ) : ℂ) = ((x - π / 4 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
  rw [besselJ_eq_sqrt_mul_re_hankelAmplitude (ν := 0) (by norm_num) hx0, hcos_eq,
    ← mul_sub, ← Complex.sub_re, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hre : |(Complex.exp (Complex.I * (hankelPhase 0 x : ℂ)) *
      (Complex.hankelAmplitude 0 x - 1)).re| ≤ C * x ^ (-(1 : ℝ)) := by
    calc |(Complex.exp (Complex.I * (hankelPhase 0 x : ℂ)) *
            (Complex.hankelAmplitude 0 x - 1)).re|
        ≤ ‖Complex.exp (Complex.I * (hankelPhase 0 x : ℂ)) *
            (Complex.hankelAmplitude 0 x - 1)‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.hankelAmplitude 0 x - 1‖ := by
            rw [norm_mul, Complex.norm_exp,
              show (Complex.I * (hankelPhase 0 x : ℂ)).re = 0 by simp,
              Real.exp_zero, one_mul]
      _ ≤ C * x ^ (-((1 : ℕ) : ℝ)) := by
            simpa [hankelCoeff_zero] using hbd x hx
      _ = C * x ^ (-(1 : ℝ)) := by norm_num
  calc sqrt (2 / (π * x)) *
        |(Complex.exp (Complex.I * (hankelPhase 0 x : ℂ)) *
          (Complex.hankelAmplitude 0 x - 1)).re|
      ≤ sqrt (2 / (π * x)) * (C * x ^ (-(1 : ℝ))) := mul_le_mul_of_nonneg_left hre (sqrt_nonneg _)
    _ = sqrt (2 / π) * C * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 : ℝ))) := by
        rw [sqrt_two_div_pi_mul_eq x hx0]; ring
    _ = sqrt (2 / π) * C * x ^ (-(3 / 2 : ℝ)) := by
        rw [← rpow_add hx0]; congr 2; norm_num

/-- **Large-argument asymptotic of `Real.besselYInt 0 x`**:
`|Y_0(x) - √(2 / (π x)) sin(x - π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ))` for `1 ≤ x`. -/
theorem exists_abs_besselYInt_zero_sub_sin_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselYInt 0 x - sqrt (2 / (π * x)) * sin (x - π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := Complex.exists_hankelAmplitude_sub_sum_le (ν := 0) (by norm_num) 1
  obtain ⟨C₂, hC₂, hbd₂⟩ := Complex.exists_norm_deriv_hankelAmplitude_order_zero_le
  refine ⟨sqrt (2 / π) * (C₁ + 2 / π * C₂), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hderiv_ph : HasDerivAt (fun ν : ℝ ↦ hankelPhase ν x) (-(π / 2)) 0 := by
    have h1 : HasDerivAt (fun ν : ℝ ↦ x - ν * π / 2 - π / 4) (0 - 1 * π / 2 - 0) 0 :=
      (((hasDerivAt_const (0 : ℝ) x).sub (((hasDerivAt_id' (0 : ℝ)).mul_const π).div_const 2)).sub
        (hasDerivAt_const (0 : ℝ) (π / 4)))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ hankelPhase_def ν x)
      |>.congr_deriv (by ring)
  have hderiv_exp :
      HasDerivAt (fun ν : ℝ ↦ Complex.exp (Complex.I * (hankelPhase ν x : ℂ)))
        (Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) * (-Complex.I * (π / 2 : ℝ))) 0 := by
    have hc : HasDerivAt (fun ν : ℝ ↦ Complex.I * (hankelPhase ν x : ℂ))
        (Complex.I * ((-(π / 2) : ℝ) : ℂ)) 0 :=
      hderiv_ph.ofReal_comp.const_mul Complex.I
    refine hc.cexp.congr_deriv ?_
    simp [hankelPhase_def]
  have hderiv_amp := (Complex.differentiableAt_hankelAmplitude_order_zero hx0).hasDerivAt
  have hderiv_prod := hderiv_exp.mul hderiv_amp
  have hderiv_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv_prod
  have hev_J : (fun ν : ℝ ↦ besselJ ν x) =ᶠ[𝓝 (0 : ℝ)]
      fun ν : ℝ ↦ sqrt (2 / (π * x)) *
        (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * Complex.hankelAmplitude ν x).re := by
    filter_upwards [eventually_gt_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with ν hν
    exact besselJ_eq_sqrt_mul_re_hankelAmplitude hν hx0
  have hderiv_J : HasDerivAt (fun ν : ℝ ↦ besselJ ν x)
      (sqrt (2 / (π * x)) *
        (Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
          (-Complex.I * (π / 2 : ℝ) * Complex.hankelAmplitude 0 x +
            deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0)).re) 0 := by
    refine ((hderiv_re.const_mul (sqrt (2 / (π * x)))).congr_of_eventuallyEq hev_J).congr_deriv ?_
    dsimp only [Complex.reCLM_apply]
    have hph0 : (hankelPhase 0 x : ℂ) = ((x - π / 4 : ℝ) : ℂ) := by
      simp [hankelPhase_def]
    rw [hph0]
    congr 2; ring
  have hY_eq : besselYInt 0 x = sqrt (2 / (π * x)) *
      (Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
        (-Complex.I * Complex.hankelAmplitude 0 x +
          (2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0)).re := by
    rw [besselYInt_zero_eq_two_div_pi_mul_deriv_order hx0, hderiv_J.deriv]
    have hscale : (2 / π) * (Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
          (-Complex.I * (π / 2 : ℝ) * Complex.hankelAmplitude 0 x +
            deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0)).re =
        (Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
          (-Complex.I * Complex.hankelAmplitude 0 x +
            (2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0)).re := by
      rw [← Complex.re_ofReal_mul]
      congr 1
      have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
      push_cast; field_simp [hpiC]
    rw [mul_left_comm (2 / π), hscale]
  have hsin_eq : sqrt (2 / (π * x)) * sin (x - π / 4) =
      sqrt (2 / (π * x)) *
        (Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) * (-Complex.I)).re := by
    rw [show Complex.I * ((x - π / 4 : ℝ) : ℂ) = ((x - π / 4 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [hY_eq, hsin_eq, ← mul_sub, ← Complex.sub_re, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hdiff_eq : Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
        (-Complex.I * Complex.hankelAmplitude 0 x +
          (2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0) -
      Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) * (-Complex.I) =
      Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
        (-Complex.I * (Complex.hankelAmplitude 0 x - 1) +
          (2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0) := by
    ring
  rw [hdiff_eq]
  have hre : |(Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
      (-Complex.I * (Complex.hankelAmplitude 0 x - 1) +
        (2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0)).re| ≤
      (C₁ + 2 / π * C₂) * x ^ (-(1 : ℝ)) := by
    have hbd1' : ‖Complex.hankelAmplitude 0 x - 1‖ ≤ C₁ / x := by
      simpa [hankelCoeff_zero, rpow_neg_one, div_eq_mul_inv] using hbd₁ x hx
    have hbd2' := hbd₂ x hx0
    have hexp_norm : ‖Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have htwo_pi : ‖(2 / (π : ℂ))‖ = 2 / π := by
      rw [show (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, norm_of_nonneg (by positivity)]
    calc |(Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) * _).re|
        ≤ ‖Complex.exp (Complex.I * ((x - π / 4 : ℝ) : ℂ)) *
            (-Complex.I * (Complex.hankelAmplitude 0 x - 1) +
              (2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖-Complex.I * (Complex.hankelAmplitude 0 x - 1) +
            (2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0‖ := by
          rw [norm_mul, hexp_norm, one_mul]
      _ ≤ ‖-Complex.I * (Complex.hankelAmplitude 0 x - 1)‖ +
            ‖(2 / (π : ℂ)) * deriv (fun ν : ℝ ↦ Complex.hankelAmplitude ν x) 0‖ :=
          norm_add_le _ _
      _ ≤ C₁ / x + 2 / π * (C₂ / x) := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, htwo_pi]
          exact add_le_add hbd1' (mul_le_mul_of_nonneg_left hbd2' (by positivity : (0 : ℝ) ≤ 2 / π))
      _ = (C₁ + 2 / π * C₂) * x ^ (-(1 : ℝ)) := by
          rw [rpow_neg_one]; ring
  calc sqrt (2 / (π * x)) * |(Complex.exp _ * _).re|
      ≤ sqrt (2 / (π * x)) * ((C₁ + 2 / π * C₂) * x ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hre (sqrt_nonneg _)
    _ = sqrt (2 / π) * (C₁ + 2 / π * C₂) * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 : ℝ))) := by
        rw [sqrt_two_div_pi_mul_eq x hx0]; ring
    _ = sqrt (2 / π) * (C₁ + 2 / π * C₂) * x ^ (-(3 / 2 : ℝ)) := by
        rw [← rpow_add hx0]; congr 2; norm_num

end Real

namespace Complex

/-- **Large-argument asymptotic of `Complex.hankelH1Int 0 x`**:
`‖H_0^{(1)}(x) - √(2 / (π x)) exp (i (x - π / 4))‖ ≤ C * x ^ (-(3 / 2 : ℝ))` for `1 ≤ x`. -/
theorem exists_norm_hankelH1Int_zero_sub_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖hankelH1Int 0 x -
          (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C_J, hC_J, hJ⟩ := Real.exists_abs_besselJ_zero_sub_cos_le
  obtain ⟨C_Y, hC_Y, hY⟩ := Real.exists_abs_besselYInt_zero_sub_sin_le
  refine ⟨C_J + C_Y, add_nonneg hC_J hC_Y, fun x hx ↦ ?_⟩
  have hsplit : hankelH1Int 0 x -
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.besselJ 0 x - Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi / 4) : ℝ) : ℂ) +
        I * ((Real.besselYInt 0 x -
          Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - Real.pi / 4) : ℝ) : ℂ) := by
    rw [hankelH1Int_def, Int.cast_zero,
      show I * ((x - Real.pi / 4 : ℝ) : ℂ) = ((x - Real.pi / 4 : ℝ) : ℂ) * I by ring,
      exp_ofReal_mul_I]
    push_cast; ring
  rw [hsplit]
  calc ‖((Real.besselJ 0 x - Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi / 4) : ℝ) : ℂ) +
          I * ((Real.besselYInt 0 x -
            Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - Real.pi / 4) : ℝ) : ℂ)‖
      ≤ |Real.besselJ 0 x - Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi / 4)| +
          |Real.besselYInt 0 x - Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - Real.pi / 4)| := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    _ ≤ C_J * x ^ (-(3 / 2 : ℝ)) + C_Y * x ^ (-(3 / 2 : ℝ)) := add_le_add (hJ x hx) (hY x hx)
    _ = (C_J + C_Y) * x ^ (-(3 / 2 : ℝ)) := by ring

/-- **Large-argument asymptotic of `Complex.hankelH2Int 0 x`**:
`‖H_0^{(2)}(x) - √(2 / (π x)) exp (-i (x - π / 4))‖ ≤ C * x ^ (-(3 / 2 : ℝ))` for `1 ≤ x`. -/
theorem exists_norm_hankelH2Int_zero_sub_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖hankelH2Int 0 x -
          (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (-I * ((x - Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_zero_sub_le
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hconj : hankelH2Int 0 x -
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (-I * ((x - Real.pi / 4 : ℝ) : ℂ)) =
      star (hankelH1Int 0 x -
        (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ))) := by
    rw [star_sub, star_mul, star_hankelH1Int, mul_comm (star (exp _)),
      Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hconj, norm_star]
  exact hbd x hx

/-- **Normalized 2D Helmholtz Green kernel asymptotic for `Complex.hankelH2Int 0 x`**:
`‖(i / 4) * H_0^{(2)}(x) - ((-1 + i) / (4 √(π x))) exp (-i x)‖ ≤ C * x ^ (-(3 / 2 : ℝ))`
for all `1 ≤ x`. -/
theorem exists_norm_quarter_I_mul_hankelH2Int_zero_sub_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖(I / 4) * hankelH2Int 0 x -
          ((-1 + I) / (4 * (Real.sqrt (Real.pi * x) : ℂ))) * exp (-I * (x : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH2Int_zero_sub_le
  refine ⟨C / 4, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hexp_pi4 : exp (I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (Real.sqrt 2 : ℂ) / 2 + I * ((Real.sqrt 2 : ℂ) / 2) := by
    rw [show I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by ring, exp_ofReal_mul_I,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hsqrt_eq : (Real.sqrt (2 / (Real.pi * x)) : ℂ) =
      (Real.sqrt 2 : ℂ) / (Real.sqrt (Real.pi * x) : ℂ) := by
    rw [Real.sqrt_div zero_le_two, ofReal_div]
  have hmain_eq : (I / 4) * ((Real.sqrt (2 / (Real.pi * x)) : ℂ) *
        exp (-I * ((x - Real.pi / 4 : ℝ) : ℂ))) =
      ((-1 + I) / (4 * (Real.sqrt (Real.pi * x) : ℂ))) * exp (-I * (x : ℂ)) := by
    have hexp_split : exp (-I * ((x - Real.pi / 4 : ℝ) : ℂ)) =
        exp (-I * (x : ℂ)) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have hmul2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    rw [hexp_split, hexp_pi4, hsqrt_eq]
    calc (I / 4) * (((Real.sqrt 2 : ℂ) / (Real.sqrt (Real.pi * x) : ℂ)) *
            (exp (-I * (x : ℂ)) * ((Real.sqrt 2 : ℂ) / 2 + I * ((Real.sqrt 2 : ℂ) / 2))))
        = (I * (1 + I) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) /
            (8 * (Real.sqrt (Real.pi * x) : ℂ))) * exp (-I * (x : ℂ)) := by ring
      _ = ((-1 + I) / (4 * (Real.sqrt (Real.pi * x) : ℂ))) * exp (-I * (x : ℂ)) := by
            rw [hmul2, show I * (1 + I) = -1 + I by linear_combination I_sq]; ring
  rw [← hmain_eq, ← mul_sub, norm_mul,
    show ‖I / 4‖ = 1 / 4 by rw [norm_div, norm_I, Complex.norm_ofNat]]
  exact (mul_le_mul_of_nonneg_left (hbd x hx) (by norm_num)).trans_eq (by ring)

/-- **Normalized 2D Helmholtz Green kernel asymptotic for `Complex.hankelH2 0 (x : ℂ)`**:
`‖(i / 4) * H_0^{(2)}(x) - ((-1 + i) / (4 √(π x))) exp (-i x)‖ ≤ C * x ^ (-(3 / 2 : ℝ))`
for all `1 ≤ x`. -/
theorem exists_norm_quarter_I_mul_hankelH2_zero_sub_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖(I / 4) * hankelH2 0 (x : ℂ) -
          ((-1 + I) / (4 * (Real.sqrt (Real.pi * x) : ℂ))) * exp (-I * (x : ℂ))‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_quarter_I_mul_hankelH2Int_zero_sub_le
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
    hankelH2_intCast_ofReal 0 (by linarith)]
  exact hbd x hx

/-! ### Shifted 2D outgoing/incoming Green kernel far-field expansion -/

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖exp (I * (a : ℂ)) - exp (I * (b : ℂ))‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun t ↦ exp (I * (t : ℂ))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (I * exp (I * (t : ℂ))) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ)) I t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul I
    exact hline.cexp.congr_deriv (by ring)
  have hbd : ∀ t ∈ uIcc a b, ‖I * exp (I * (t : ℂ))‖ ≤ 1 := fun t _ ↦ by
    rw [norm_mul, norm_I, one_mul, Complex.norm_exp]; simp
  by_cases hab : a ≤ b
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt)
      (fun t ht ↦ hbd t (uIcc_of_le hab ▸ Ico_subset_Icc_self ht)) b ⟨hab, le_rfl⟩
    rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    simpa [f, norm_sub_rev] using hmvt
  · push Not at hab
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt)
      (fun t ht ↦ hbd t (uIcc_of_ge hab.le ▸ Ico_subset_Icc_self ht)) a ⟨hab.le, le_rfl⟩
    rw [abs_of_pos (sub_pos.mpr hab)]
    simpa [f] using hmvt

private lemma norm_sub_scale_eq {R : ℝ} (θ r : EuclideanSpace ℝ (Fin 2)) :
    ‖R • θ - r‖ ^ 2 = R ^ 2 * ‖θ‖ ^ 2 - 2 * R * ⟪θ, r⟫_ℝ + ‖r‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma hankel_farField_amp_error_le {k R rMax : ℝ} (hk : 0 < k) (hr : 0 ≤ rMax)
    (hR_pos : 0 < R) {θ r : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) (hrm : ‖r‖ ≤ rMax)
    (hd_lo : R / 2 ≤ ‖R • θ - r‖) :
    let d := ‖R • θ - r‖
    ‖((-1 + I) / (4 * (Real.sqrt (Real.pi * (k * d)) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ)) -
      ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ))‖ ≤
      (Real.sqrt 2 / (2 * Real.sqrt (k * Real.pi)) * rMax) * R ^ (-(3 / 2 : ℝ)) := by
  intro d
  have hd_pos : 0 < d := by linarith
  have hsqrt_2 : ‖((-1 + I : ℂ) / 4)‖ = Real.sqrt 2 / 4 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have hsqrt_diff : |(Real.sqrt d)⁻¹ - (Real.sqrt R)⁻¹| ≤
      2 * rMax * R ^ (-(3 / 2 : ℝ)) := by
    have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hsub_d : |R - d| ≤ rMax := by
      rw [abs_sub_comm]
      calc |d - R| = |‖R • θ - r‖ - ‖R • θ‖| := by
            rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hθ, mul_one]
        _ ≤ ‖(R • θ - r) - R • θ‖ := abs_norm_sub_norm_le _ _
        _ = ‖r‖ := by rw [sub_sub_cancel_left, norm_neg]
        _ ≤ rMax := hrm
    have hfac_eq : (Real.sqrt d)⁻¹ - (Real.sqrt R)⁻¹ =
        (R - d) / (Real.sqrt d * Real.sqrt R * (Real.sqrt d + Real.sqrt R)) := by
      have hsq : Real.sqrt R ^ 2 - Real.sqrt d ^ 2 = R - d := by
        rw [Real.sq_sqrt hR_pos.le, Real.sq_sqrt hd_pos.le]
      field_simp [hsd.ne', hsR.ne', (by positivity : Real.sqrt d + Real.sqrt R ≠ 0)]
      nlinarith [Real.sq_sqrt hR_pos.le, Real.sq_sqrt hd_pos.le]
    have hdenom_lo : (1 / 2 : ℝ) * R ^ (3 / 2 : ℝ) ≤
        Real.sqrt d * Real.sqrt R * (Real.sqrt d + Real.sqrt R) := by
      have hsqrtR_cube : R ^ (3 / 2 : ℝ) = Real.sqrt R * (Real.sqrt R * Real.sqrt R) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; norm_num
      have hprod_lo : (1 / 2 : ℝ) * (Real.sqrt R * Real.sqrt R) ≤
          Real.sqrt d * (Real.sqrt d + Real.sqrt R) := by
        nlinarith [Real.sq_sqrt hR_pos.le, Real.sq_sqrt hd_pos.le, hR_pos.le, hd_lo]
      rw [hsqrtR_cube]
      nlinarith [hsR.le]
    have hden_pos : 0 < Real.sqrt d * Real.sqrt R * (Real.sqrt d + Real.sqrt R) := by positivity
    rw [hfac_eq, abs_div, abs_of_pos hden_pos]
    calc |R - d| / (Real.sqrt d * Real.sqrt R * (Real.sqrt d + Real.sqrt R))
        ≤ rMax / ((1 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) :=
          div_le_div₀ hr hsub_d (by positivity) hdenom_lo
      _ = 2 * rMax * R ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hR_pos.le]; ring
  have hexp_norm : ‖exp (-I * ((k * d : ℝ) : ℂ))‖ = 1 := by
    rw [show -I * ((k * d : ℝ) : ℂ) = ((-(k * d) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hpull :
      ((-1 + I) / (4 * (Real.sqrt (Real.pi * (k * d)) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ)) -
        ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ)) =
        ((-1 + I) / 4) * (((((Real.sqrt (k * Real.pi))⁻¹ *
          ((Real.sqrt d)⁻¹ - (Real.sqrt R)⁻¹) : ℝ) : ℂ)) * exp (-I * ((k * d : ℝ) : ℂ))) := by
    have hkd_rt : Real.sqrt (Real.pi * (k * d)) = Real.sqrt (k * Real.pi) * Real.sqrt d := by
      rw [show Real.pi * (k * d) = (k * Real.pi) * d by ring, Real.sqrt_mul (by positivity)]
    have hkR_rt : Real.sqrt (k * Real.pi * R) = Real.sqrt (k * Real.pi) * Real.sqrt R := by
      rw [show k * Real.pi * R = (k * Real.pi) * R by ring, Real.sqrt_mul (by positivity)]
    rw [hkd_rt, hkR_rt]
    push_cast; ring
  rw [hpull, norm_mul, norm_mul, hsqrt_2, hexp_norm, mul_one, norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity)]
  calc Real.sqrt 2 / 4 * ((Real.sqrt (k * Real.pi))⁻¹ * |(Real.sqrt d)⁻¹ - (Real.sqrt R)⁻¹|)
      ≤ Real.sqrt 2 / 4 * ((Real.sqrt (k * Real.pi))⁻¹ * (2 * rMax * R ^ (-(3 / 2 : ℝ)))) := by
        gcongr
    _ = (Real.sqrt 2 / (2 * Real.sqrt (k * Real.pi)) * rMax) * R ^ (-(3 / 2 : ℝ)) := by ring

private lemma hankel_farField_phase_error_le {k R rMax : ℝ} (hk : 0 < k) (hR_pos : 0 < R)
    (h2rm : 2 * rMax ≤ R) {θ r : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) (hrm : ‖r‖ ≤ rMax)
    (hd_lo : R / 2 ≤ ‖R • θ - r‖) :
    let d := ‖R • θ - r‖
    ‖((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ)) -
      ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
        exp (-I * ((k * R : ℝ) : ℂ)) * exp (I * ((k * ⟪θ, r⟫_ℝ : ℝ) : ℂ))‖ ≤
      (Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi)) * (k * rMax ^ 2)) * R ^ (-(3 / 2 : ℝ)) := by
  intro d
  have hsqrt_2 : ‖((-1 + I : ℂ) / 4)‖ = Real.sqrt 2 / 4 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have hd_sub_u : |-(k * d) - (-(k * (R - ⟪θ, r⟫_ℝ)))| ≤ k * rMax ^ 2 / R := by
    have hinner_abs : |⟪θ, r⟫_ℝ| ≤ rMax := by
      have hcs := abs_real_inner_le_norm θ r
      rw [hθ, one_mul] at hcs
      exact hcs.trans hrm
    have hdu_pos : R ≤ d + (R - ⟪θ, r⟫_ℝ) := by linarith [abs_le.mp hinner_abs]
    have hsq_diff : d ^ 2 - (R - ⟪θ, r⟫_ℝ) ^ 2 = ‖r‖ ^ 2 - ⟪θ, r⟫_ℝ ^ 2 := by
      dsimp only [d]
      rw [norm_sub_scale_eq θ r, hθ, one_pow, mul_one]; ring
    have hsq_abs : |d ^ 2 - (R - ⟪θ, r⟫_ℝ) ^ 2| ≤ rMax ^ 2 := by
      rw [hsq_diff]
      have hcs := abs_real_inner_le_norm θ r
      rw [hθ, one_mul] at hcs
      have hnonneg : 0 ≤ ‖r‖ ^ 2 - ⟪θ, r⟫_ℝ ^ 2 := by
        nlinarith [sq_abs ⟪θ, r⟫_ℝ, abs_nonneg ⟪θ, r⟫_ℝ, norm_nonneg r]
      rw [abs_of_nonneg hnonneg]
      nlinarith [sq_nonneg ⟪θ, r⟫_ℝ, norm_nonneg r]
    have hfac : d - (R - ⟪θ, r⟫_ℝ) = (d ^ 2 - (R - ⟪θ, r⟫_ℝ) ^ 2) / (d + (R - ⟪θ, r⟫_ℝ)) := by
      have hne : d + (R - ⟪θ, r⟫_ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
    have hkd_diff : |-(k * d) - (-(k * (R - ⟪θ, r⟫_ℝ)))| = k * |d - (R - ⟪θ, r⟫_ℝ)| := by
      rw [show -(k * d) - (-(k * (R - ⟪θ, r⟫_ℝ))) = -k * (d - (R - ⟪θ, r⟫_ℝ)) by ring,
        abs_mul, abs_neg, abs_of_pos hk]
    have hsum_pos : 0 < d + (R - ⟪θ, r⟫_ℝ) := by linarith
    rw [hkd_diff, hfac, abs_div, abs_of_pos hsum_pos]
    calc k * (|d ^ 2 - (R - ⟪θ, r⟫_ℝ) ^ 2| / (d + (R - ⟪θ, r⟫_ℝ)))
        ≤ k * (rMax ^ 2 / R) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg _) hsq_abs hR_pos hdu_pos) hk.le
      _ = k * rMax ^ 2 / R := by ring
  have hexp_eq : exp (-I * ((k * R : ℝ) : ℂ)) * exp (I * ((k * ⟪θ, r⟫_ℝ : ℝ) : ℂ)) =
      exp (I * ((-(k * (R - ⟪θ, r⟫_ℝ)) : ℝ) : ℂ)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have hexp_diff := (norm_exp_I_mul_sub_exp_I_mul_le (-(k * d)) (-(k * (R - ⟪θ, r⟫_ℝ)))).trans
    hd_sub_u
  have hpref_norm : ‖((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ)))‖ =
      Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi)) * R ^ (-(1 / 2 : ℝ)) := by
    have hkR_rt : Real.sqrt (k * Real.pi * R) = Real.sqrt (k * Real.pi) * Real.sqrt R := by
      rw [show k * Real.pi * R = (k * Real.pi) * R by ring, Real.sqrt_mul (by positivity)]
    rw [hkR_rt, ofReal_mul,
      show (-1 + I) / (4 * ((Real.sqrt (k * Real.pi) : ℂ) * (Real.sqrt R : ℂ))) =
        ((-1 + I) / 4) * (((Real.sqrt (k * Real.pi))⁻¹ * (Real.sqrt R)⁻¹ : ℝ) : ℂ) by
        push_cast; ring,
      norm_mul, hsqrt_2, norm_real, Real.norm_of_nonneg (by positivity),
      Real.sqrt_eq_rpow R, ← Real.rpow_neg hR_pos.le]
    ring
  rw [mul_assoc _ (exp (-I * ((k * R : ℝ) : ℂ))) _, hexp_eq,
    show (-I * ((k * d : ℝ) : ℂ)) = I * ((-(k * d) : ℝ) : ℂ) by push_cast; ring]
  calc ‖((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            exp (I * ((-(k * d) : ℝ) : ℂ)) -
          ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            exp (I * ((-(k * (R - ⟪θ, r⟫_ℝ)) : ℝ) : ℂ))‖
      = ‖((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ)))‖ *
          ‖exp (I * ((-(k * d) : ℝ) : ℂ)) -
            exp (I * ((-(k * (R - ⟪θ, r⟫_ℝ)) : ℝ) : ℂ))‖ := by
        rw [← mul_sub, norm_mul]
    _ ≤ (Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi)) * R ^ (-(1 / 2 : ℝ))) *
          (k * rMax ^ 2 * R ^ (-(1 : ℝ))) := by
        rw [hpref_norm]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.rpow_neg_one, div_eq_mul_inv] using hexp_diff) (by positivity)
    _ = (Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi)) * (k * rMax ^ 2)) *
          (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 : ℝ))) := by ring
    _ = (Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi)) * (k * rMax ^ 2)) * R ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hR_pos]; congr 2; norm_num

/-- **Far-field asymptotic of the shifted 2D Helmholtz Green kernel** (`Complex.hankelH2Int 0`):
for positive wavenumber `k > 0` and disk bound `rMax ≥ 0`, there exist `R₀ ≥ 1` and `C ≥ 0`
such that for all `R ≥ R₀`, `‖θ‖ = 1`, and `‖r‖ ≤ rMax`,
`‖(i / 4) H_0^{(2)}(k ‖R θ - r‖) - ((-1 + i) / (4 √(k π R))) e^{-i k R} e^{i k ⟨θ, r⟩}‖`
is bounded by `C R^{-(3/2)}`. -/
theorem exists_norm_quarter_I_mul_hankelH2Int_zero_norm_sub_le {k rMax : ℝ} (hk : 0 < k)
    (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₀ ≤ R → ∀ θ r : EuclideanSpace ℝ (Fin 2),
      ‖θ‖ = 1 → ‖r‖ ≤ rMax →
      ‖(I / 4) * hankelH2Int 0 (k * ‖R • θ - r‖) -
          ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            exp (-I * ((k * R : ℝ) : ℂ)) * exp (I * ((k * ⟪θ, r⟫_ℝ : ℝ) : ℂ))‖ ≤
        C * R ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_quarter_I_mul_hankelH2Int_zero_sub_le
  let R₀ : ℝ := max 1 (2 * rMax + 2 / k)
  let c₁ : ℝ := C₀ * (2 / k) ^ (3 / 2 : ℝ)
  let c₂ : ℝ := Real.sqrt 2 / (2 * Real.sqrt (k * Real.pi)) * rMax
  let c₃ : ℝ := Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi)) * (k * rMax ^ 2)
  refine ⟨R₀, le_max_left _ _, c₁ + c₂ + c₃, by positivity, fun R hR θ r hθ hrm ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_bound : 2 * rMax + 2 / k ≤ R := (le_max_right _ _).trans hR
  have h2rm : 2 * rMax ≤ R := by linarith [div_pos two_pos hk]
  have h2k : 2 / k ≤ R := by linarith
  set d : ℝ := ‖R • θ - r‖
  have hd_lo : R / 2 ≤ d := by
    have htri := norm_sub_norm_le (R • θ) r
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hθ, mul_one] at htri
    linarith
  have hkd : 1 ≤ k * d := by
    have : 2 ≤ k * R := (div_le_iff₀' hk).mp h2k
    nlinarith
  have hterm1 : ‖(I / 4) * hankelH2Int 0 (k * d) -
      ((-1 + I) / (4 * (Real.sqrt (Real.pi * (k * d)) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ))‖ ≤
      c₁ * R ^ (-(3 / 2 : ℝ)) := by
    have hk_half : (k * d) ^ (-(3 / 2 : ℝ)) ≤ ((k / 2) * R) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
    calc ‖(I / 4) * hankelH2Int 0 (k * d) - _‖
        ≤ C₀ * (k * d) ^ (-(3 / 2 : ℝ)) := hbd (k * d) hkd
      _ ≤ C₀ * ((k / 2) * R) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hk_half hC₀
      _ = C₀ * (k / 2) ^ (-(3 / 2 : ℝ)) * R ^ (-(3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hR_pos.le]; ring
      _ = c₁ * R ^ (-(3 / 2 : ℝ)) := by
          rw [show (k / 2) ^ (-(3 / 2 : ℝ)) = (2 / k) ^ (3 / 2 : ℝ) by
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]]
  have hterm2 := hankel_farField_amp_error_le hk hr hR_pos hθ hrm hd_lo
  have hterm3 := hankel_farField_phase_error_le hk hR_pos h2rm hθ hrm hd_lo
  have htri3 := norm_sub_le_norm_sub_add_norm_sub
    ((I / 4) * hankelH2Int 0 (k * d))
    (((-1 + I) / (4 * (Real.sqrt (Real.pi * (k * d)) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ)))
    (((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) * exp (-I * ((k * R : ℝ) : ℂ)) *
      exp (I * ((k * ⟪θ, r⟫_ℝ : ℝ) : ℂ)))
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (((-1 + I) / (4 * (Real.sqrt (Real.pi * (k * d)) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ)))
    (((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) * exp (-I * ((k * d : ℝ) : ℂ)))
    (((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) * exp (-I * ((k * R : ℝ) : ℂ)) *
      exp (I * ((k * ⟪θ, r⟫_ℝ : ℝ) : ℂ)))
  calc ‖(I / 4) * hankelH2Int 0 (k * d) -
          ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            exp (-I * ((k * R : ℝ) : ℂ)) * exp (I * ((k * ⟪θ, r⟫_ℝ : ℝ) : ℂ))‖
      ≤ (c₁ * R ^ (-(3 / 2 : ℝ))) + ((c₂ * R ^ (-(3 / 2 : ℝ))) + (c₃ * R ^ (-(3 / 2 : ℝ)))) := by
        linarith
    _ = (c₁ + c₂ + c₃) * R ^ (-(3 / 2 : ℝ)) := by ring

/-- **Far-field asymptotic of the shifted 2D Helmholtz Green kernel** (`Complex.hankelH2 0`):
for positive wavenumber `k > 0` and disk bound `rMax ≥ 0`, there exist `R₀ ≥ 1` and `C ≥ 0`
such that for all `R ≥ R₀`, `‖θ‖ = 1`, and `‖r‖ ≤ rMax`,
`‖(i / 4) H_0^{(2)}(k ‖R θ - r‖) - ((-1 + i) / (4 √(k π R))) e^{-i k R} e^{i k ⟨θ, r⟩}‖`
is bounded by `C R^{-(3/2)}`. -/
theorem exists_norm_quarter_I_mul_hankelH2_zero_norm_sub_le {k rMax : ℝ} (hk : 0 < k)
    (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₀ ≤ R → ∀ θ r : EuclideanSpace ℝ (Fin 2),
      ‖θ‖ = 1 → ‖r‖ ≤ rMax →
      ‖(I / 4) * hankelH2 0 ((k * ‖R • θ - r‖ : ℝ) : ℂ) -
          ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            exp (-I * ((k * R : ℝ) : ℂ)) * exp (I * ((k * ⟪θ, r⟫_ℝ : ℝ) : ℂ))‖ ≤
        C * R ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ := exists_norm_quarter_I_mul_hankelH2Int_zero_norm_sub_le hk hr
  refine ⟨max R₀ (2 * rMax + 1), le_max_of_le_left hR₀, C, hC, fun R hR θ r hθ hrm ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [(le_max_left R₀ (2 * rMax + 1)).trans hR]
  have hd_pos : 0 < ‖R • θ - r‖ := by
    have h2 : 2 * rMax + 1 ≤ R := (le_max_right R₀ (2 * rMax + 1)).trans hR
    have htri := norm_sub_norm_le (R • θ) r
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hθ, mul_one] at htri
    linarith
  rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
    hankelH2_intCast_ofReal 0 (mul_pos hk hd_pos)]
  exact hbd R ((le_max_left R₀ _).trans hR) θ r hθ hrm

end Complex

end
