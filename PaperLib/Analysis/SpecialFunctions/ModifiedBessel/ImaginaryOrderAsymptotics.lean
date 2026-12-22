module

public import PaperLib.Analysis.Fourier.KontorovichLebedev.MacdonaldComplex
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Small-Argument Asymptotics for Imaginary-Order `K_{i τ}`

Polar form of `Γ(1 ± i τ)` via the Coulomb-type Gamma phase shift `Real.besselKImagPhase`,
together with small-argument asymptotics and radial derivative estimates for `Real.besselKImag`.

## Main declarations

* `Real.besselKImagPhase`, `Real.besselKImagPhase_def`, `Real.besselKImagPhase_zero`,
  `Complex.Gamma_one_add_I_mul_ne_zero`, `Complex.norm_sq_Gamma_one_add_I_mul`,
  `Complex.norm_Gamma_one_add_I_mul`, `Complex.Gamma_one_add_I_mul_eq_polar`,
  `Complex.Gamma_one_sub_I_mul_eq_polar`: Coulomb-type Gamma phase shift and polar formulas for
  `Γ(1 ± i τ)`.
* `Real.besselKImagLeadCoeff`, `Real.besselKImagAsymp`, `Real.besselKImagRemainder`,
  `Real.isBigO_besselKImagRemainder_nhdsGT_zero`,
  `Real.isBigO_mul_deriv_besselKImagRemainder_nhdsGT_zero`, `Real.mul_deriv_besselKImag_mul_eq`,
  `Real.isBigO_mul_deriv_besselKImag_mul_sub_nhdsGT_zero`: small-argument asymptotics of
  `K_{i τ}(x)` and `r ∂_r K_{i τ}(κ r)` as `x, r → 0⁺`.

## References

* Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, R. G. G.
  Amorin, *Quantum motion of a point particle in the presence of the Aharonov--Bohm potential in
  curved space*, arXiv:1502.07151 (2015) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set Asymptotics
open scoped Nat Topology Real

/-! ### 1. Coulomb / imaginary-order Gamma phase shift -/

namespace Real

/-- Coulomb-type Gamma phase shift `arg Γ(1 + i τ)` for `Real.besselKImag τ`. -/
def besselKImagPhase (τ : ℝ) : ℝ :=
  Complex.arg (Complex.Gamma (1 + Complex.I * (τ : ℂ)))

/-- Unfolding formula for `Real.besselKImagPhase`. -/
theorem besselKImagPhase_def (τ : ℝ) :
    besselKImagPhase τ = Complex.arg (Complex.Gamma (1 + Complex.I * (τ : ℂ))) := by rfl

/-- At order zero, `Real.besselKImagPhase 0 = 0`. -/
@[simp, grind =]
theorem besselKImagPhase_zero : besselKImagPhase 0 = 0 := by
  simp [besselKImagPhase_def]

end Real

namespace Complex

/-- Non-vanishing of `Γ(1 + i τ)` for every `τ : ℝ`. -/
theorem Gamma_one_add_I_mul_ne_zero (τ : ℝ) : Gamma (1 + I * (τ : ℂ)) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simp)

/-- Squared modulus identity `‖Γ(1 + i τ)‖^2 = π * τ / sinh (π * τ)` for `τ ≠ 0`. -/
theorem norm_sq_Gamma_one_add_I_mul {τ : ℝ} (hτ : τ ≠ 0) :
    ‖Gamma (1 + I * (τ : ℂ))‖ ^ 2 = Real.pi * τ / Real.sinh (Real.pi * τ) := by
  have hIτ : I * (τ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hτ)
  have hconj : starRingEnd ℂ (Gamma (1 + I * (τ : ℂ))) = Gamma (1 - I * (τ : ℂ)) := by
    rw [← Gamma_conj, map_add, map_one, map_mul, conj_I, conj_ofReal]; congr 1; ring
  have hadd : Gamma (1 + I * (τ : ℂ)) = (I * (τ : ℂ)) * Gamma (I * (τ : ℂ)) := by
    rw [add_comm, Gamma_add_one _ hIτ]
  have hrefl := Gamma_mul_Gamma_one_sub (I * (τ : ℂ))
  have hsin : sin ((Real.pi : ℂ) * (I * (τ : ℂ))) = I * (Real.sinh (Real.pi * τ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (I * (τ : ℂ)) = ((Real.pi * τ : ℝ) : ℂ) * I by push_cast; ring,
      sin_mul_I, ofReal_sinh]; ring
  have hsinh_ne : (Real.sinh (Real.pi * τ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hτ))
  refine ofReal_injective ?_
  rw [← normSq_eq_norm_sq, ← mul_conj, hconj, hadd, mul_assoc, hrefl, hsin]
  push_cast; field_simp [I_ne_zero, hsinh_ne]

/-- Modulus identity `‖Γ(1 + i τ)‖ = √(π * τ / sinh (π * τ))` for `τ ≠ 0`. -/
theorem norm_Gamma_one_add_I_mul {τ : ℝ} (hτ : τ ≠ 0) :
    ‖Gamma (1 + I * (τ : ℂ))‖ = Real.sqrt (Real.pi * τ / Real.sinh (Real.pi * τ)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_Gamma_one_add_I_mul hτ]

/-- Polar decomposition of `Γ(1 + i τ)` for `τ ≠ 0`. -/
theorem Gamma_one_add_I_mul_eq_polar {τ : ℝ} (hτ : τ ≠ 0) :
    Gamma (1 + I * (τ : ℂ)) =
      (Real.sqrt (Real.pi * τ / Real.sinh (Real.pi * τ)) : ℂ) *
        exp (I * (Real.besselKImagPhase τ : ℂ)) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I (Gamma (1 + I * (τ : ℂ)))]
  rw [norm_Gamma_one_add_I_mul hτ, Real.besselKImagPhase_def, mul_comm _ I]

/-- Polar decomposition of `Γ(1 - i τ)` for `τ ≠ 0`, valid for all argument values. -/
theorem Gamma_one_sub_I_mul_eq_polar {τ : ℝ} (hτ : τ ≠ 0) :
    Gamma (1 - I * (τ : ℂ)) =
      (Real.sqrt (Real.pi * τ / Real.sinh (Real.pi * τ)) : ℂ) *
        exp (-I * (Real.besselKImagPhase τ : ℂ)) := by
  have hconj : Gamma (1 - I * (τ : ℂ)) = starRingEnd ℂ (Gamma (1 + I * (τ : ℂ))) := by
    rw [← Gamma_conj, map_add, map_one, map_mul, conj_I, conj_ofReal]; congr 1; ring
  rw [hconj, Gamma_one_add_I_mul_eq_polar hτ, map_mul, conj_ofReal, ← exp_conj,
    map_mul, conj_I, conj_ofReal]

end Complex

/-! ### 2. Small-argument asymptotic and derivative bounds for `Real.besselKImag` -/

namespace Real

private lemma mul_sinh_pi_mul_pos {τ : ℝ} (hτ : τ ≠ 0) : 0 < τ * sinh (π * τ) := by
  rcases lt_or_gt_of_ne hτ with h | h
  · exact mul_pos_of_neg_of_neg h (sinh_neg_iff.mpr (mul_neg_of_pos_of_neg pi_pos h))
  · exact mul_pos h (sinh_pos_iff.mpr (mul_pos pi_pos h))

private lemma pi_mul_div_sinh_pi_mul_pos {τ : ℝ} (hτ : τ ≠ 0) :
    0 < π * τ / sinh (π * τ) := by
  have hsh : sinh (π * τ) ≠ 0 := sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero hτ)
  rw [show π * τ / sinh (π * τ) =
      π * (τ * sinh (π * τ)) / sinh (π * τ) ^ 2 by field_simp [hsh]]
  exact div_pos (mul_pos pi_pos (mul_sinh_pi_mul_pos hτ)) (sq_pos_of_ne_zero hsh)

/-- Signed small-argument leading amplitude `-sign τ * √(π / (τ * sinh (π * τ)))` for
`Real.besselKImag τ` (matching `-√(π / (τ * sinh (π * τ)))` when `0 < τ` and preserving evenness
of `besselKImagAsymp` in `τ`). -/
def besselKImagLeadCoeff (τ : ℝ) : ℝ :=
  -(Real.sign τ) * sqrt (π / (τ * sinh (π * τ)))

/-- Unfolding formula for `Real.besselKImagLeadCoeff`. -/
theorem besselKImagLeadCoeff_def (τ : ℝ) :
    besselKImagLeadCoeff τ = -(Real.sign τ) * sqrt (π / (τ * sinh (π * τ))) := by rfl

/-- At `τ = 0`, `Real.besselKImagLeadCoeff 0 = 0`. -/
@[simp, grind =]
theorem besselKImagLeadCoeff_zero : besselKImagLeadCoeff 0 = 0 := by
  simp [besselKImagLeadCoeff_def]

/-- Oddness in order: `Real.besselKImagLeadCoeff (-τ) = -Real.besselKImagLeadCoeff τ`. -/
@[simp, grind =]
theorem besselKImagLeadCoeff_neg (τ : ℝ) :
    besselKImagLeadCoeff (-τ) = -besselKImagLeadCoeff τ := by
  simp [besselKImagLeadCoeff_def, Real.sign_neg, sinh_neg]

/-- Positive-order formula `besselKImagLeadCoeff τ = -√(π / (τ * sinh (π * τ)))` for `0 < τ`. -/
theorem besselKImagLeadCoeff_of_pos {τ : ℝ} (hτ : 0 < τ) :
    besselKImagLeadCoeff τ = -sqrt (π / (τ * sinh (π * τ))) := by
  simp [besselKImagLeadCoeff_def, Real.sign_of_pos hτ]

/-- Negative-order formula `besselKImagLeadCoeff τ = √(π / (τ * sinh (π * τ)))` for `τ < 0`. -/
theorem besselKImagLeadCoeff_of_neg {τ : ℝ} (hτ : τ < 0) :
    besselKImagLeadCoeff τ = sqrt (π / (τ * sinh (π * τ))) := by
  simp [besselKImagLeadCoeff_def, Real.sign_of_neg hτ]

/-- Strict negativity of `Real.besselKImagLeadCoeff τ * τ` for every `τ ≠ 0`. -/
theorem besselKImagLeadCoeff_mul_neg {τ : ℝ} (hτ : τ ≠ 0) :
    besselKImagLeadCoeff τ * τ < 0 := by
  have hsqrt : 0 < sqrt (π / (τ * sinh (π * τ))) :=
    sqrt_pos.mpr (div_pos pi_pos (mul_sinh_pi_mul_pos hτ))
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · rw [besselKImagLeadCoeff_of_neg hlt]; exact mul_neg_of_pos_of_neg hsqrt hlt
  · rw [besselKImagLeadCoeff_of_pos hgt]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsqrt) hgt

/-- Non-vanishing of `Real.besselKImagLeadCoeff τ` for `τ ≠ 0`. -/
theorem besselKImagLeadCoeff_ne_zero {τ : ℝ} (hτ : τ ≠ 0) : besselKImagLeadCoeff τ ≠ 0 :=
  left_ne_zero_of_mul (besselKImagLeadCoeff_mul_neg hτ).ne

/-- Strict negativity of `Real.besselKImagLeadCoeff τ` for `0 < τ`. -/
theorem besselKImagLeadCoeff_neg_of_pos {τ : ℝ} (hτ : 0 < τ) :
    besselKImagLeadCoeff τ < 0 := by
  rw [besselKImagLeadCoeff_of_pos hτ]
  exact neg_lt_zero.mpr (sqrt_pos.mpr (div_pos pi_pos (mul_sinh_pi_mul_pos hτ.ne')))

/-- Small-argument oscillatory leading term for `Real.besselKImag τ x`:
`besselKImagLeadCoeff τ * sin (τ * log (x / 2) - besselKImagPhase τ)`. -/
def besselKImagAsymp (τ x : ℝ) : ℝ :=
  besselKImagLeadCoeff τ * sin (τ * log (x / 2) - besselKImagPhase τ)

/-- Unfolding formula for `Real.besselKImagAsymp`. -/
theorem besselKImagAsymp_def (τ x : ℝ) :
    besselKImagAsymp τ x = besselKImagLeadCoeff τ * sin (τ * log (x / 2) - besselKImagPhase τ) := by
  rfl

/-- Evenness in order: `Real.besselKImagAsymp (-τ) x = Real.besselKImagAsymp τ x`. -/
@[simp, grind =]
theorem besselKImagAsymp_neg_left (τ x : ℝ) :
    besselKImagAsymp (-τ) x = besselKImagAsymp τ x := by
  rw [besselKImagAsymp_def, besselKImagAsymp_def, besselKImagLeadCoeff_neg]
  have hconj : Complex.Gamma (1 + Complex.I * ((-τ : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.Gamma (1 + Complex.I * (τ : ℂ))) := by
    rw [← Complex.Gamma_conj, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  have harg : besselKImagPhase (-τ) =
      if besselKImagPhase τ = π then π else -besselKImagPhase τ := by
    simpa only [besselKImagPhase_def, hconj] using
      Complex.arg_conj (Complex.Gamma (1 + Complex.I * (τ : ℂ)))
  rw [harg]
  split_ifs with hπ
  · rw [hπ, show (-τ) * log (x / 2) - π = -(τ * log (x / 2) + π) by ring, sin_neg, sin_add_pi,
      show τ * log (x / 2) - π = -(π - τ * log (x / 2)) by ring, sin_neg, sin_pi_sub]; ring
  · rw [show (-τ) * log (x / 2) - -besselKImagPhase τ = -(τ * log (x / 2) - besselKImagPhase τ)
      by ring, sin_neg]; ring

/-- Small-argument remainder `Real.besselKImag τ x - Real.besselKImagAsymp τ x`. -/
def besselKImagRemainder (τ x : ℝ) : ℝ :=
  besselKImag τ x - besselKImagAsymp τ x

/-- Unfolding formula for `Real.besselKImagRemainder`. -/
theorem besselKImagRemainder_def (τ x : ℝ) :
    besselKImagRemainder τ x = besselKImag τ x - besselKImagAsymp τ x := by rfl

/-- Exact small-argument decomposition of `Real.besselKImag τ x`. -/
theorem besselKImag_eq_asymp_add_remainder (τ x : ℝ) :
    besselKImag τ x = besselKImagAsymp τ x + besselKImagRemainder τ x := by
  rw [besselKImagRemainder_def]; ring

/-- Evenness in order: `Real.besselKImagRemainder (-τ) x = Real.besselKImagRemainder τ x`. -/
@[simp, grind =]
theorem besselKImagRemainder_neg_left (τ x : ℝ) :
    besselKImagRemainder (-τ) x = besselKImagRemainder τ x := by
  simp only [besselKImagRemainder_def, besselKImag_neg_left, besselKImagAsymp_neg_left]

private lemma mul_cpow_ofReal_pos_c {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (w * (r : ℂ)) ^ s = w ^ s * (r : ℂ) ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw hrC), Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hrC, Complex.log_mul_ofReal r hr w hw, ← Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add, mul_comm]

private lemma isBigO_const_mul_pow_two_c (a : ℂ) :
    (fun r : ℝ ↦ a * (r : ℂ) ^ 2) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
  refine IsBigO.of_bound ‖a‖ ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs, abs_of_pos hr.1,
    norm_of_nonneg (rpow_nonneg hr.1.le _), rpow_two]

private lemma isBigO_pow_hg_c (a b c : ℂ) :
    (fun r : ℝ ↦ a * (r : ℂ) ^ 2 * Complex.regularizedHGFun 0 {b} (c * (r : ℂ) ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
  have hcont : Continuous (Complex.regularizedHGFun 0 {b}) := continuous_iff_continuousAt.mpr
    fun w ↦ (Complex.hasDerivAt_regularizedHGFun_zero_singleton b w).continuousAt
  simpa using (isBigO_const_mul_pow_two_c a).mul
    (((hcont.comp (by fun_prop : Continuous fun s : ℝ ↦ c * (s : ℂ) ^ 2)).continuousAt.isBigO_one
      ℝ).mono nhdsWithin_le_nhds)

private lemma besselI_sub_lead_pair_of_re_zero {ν : ℂ} (hν_re : ν.re = 0) :
    let F : ℝ → ℂ := fun x ↦
      Complex.besselI ν (x : ℂ) -
        (1 / 2 : ℂ) ^ ν / Complex.Gamma (1 + ν) * (x : ℂ) ^ ν
    (∀ x : ℝ, 0 < x → DifferentiableAt ℝ F x) ∧
    (F =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ))) ∧
    ((fun x : ℝ ↦ (x : ℂ) * deriv F x) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ))) := by
  intro F
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  set c : ℂ := (1 / 2 : ℂ) ^ 2
  set A : ℂ := (1 / 2 : ℂ) ^ ν
  let g : ℝ → ℂ := fun x ↦
    Complex.regularizedHGFun 0 {ν + 1} (c * (x : ℂ) ^ 2) - (Complex.Gamma (1 + ν))⁻¹
  have hH0 : Complex.regularizedHGFun 0 {ν + 1} 0 = (Complex.Gamma (1 + ν))⁻¹ := by
    simp [Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff_zero_singleton, add_comm]
  have hdg : ∀ x : ℝ, HasDerivAt g
      (2 * c * (x : ℂ) * Complex.regularizedHGFun 0 {ν + 2} (c * (x : ℂ) ^ 2)) x := fun x ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ) ^ 2) (2 * c * (x : ℂ)) x :=
      (((by simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal :
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (x : ℂ)) x)).const_mul c).congr_deriv (by ring)
    exact (((Complex.hasDerivAt_regularizedHGFun_zero_singleton (ν + 1)
      (c * (x : ℂ) ^ 2)).comp x hsq).sub_const _).congr_deriv
      (by rw [show ν + 1 + 1 = ν + 2 by ring]; ring)
  have hg0 : g =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ)) := by
    have hq : Tendsto (fun x : ℝ ↦ c * (x : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun x : ℝ ↦ c * (x : ℂ) ^ 2).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hd :=
      ((Complex.hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) 0).isBigO_sub).comp_tendsto hq
    exact (hd.trans ((isBigO_const_mul_pow_two_c c).congr'
      (Eventually.of_forall fun _ ↦ (sub_zero _).symm) (Eventually.of_forall fun _ ↦ rfl))).congr'
      (Eventually.of_forall fun x ↦ by dsimp only [g, Function.comp_apply]; rw [hH0])
      (Eventually.of_forall fun _ ↦ rfl)
  have hg1 : (fun x : ℝ ↦ (x : ℂ) * deriv g x) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ)) := by
    have hrg : (fun s : ℝ ↦ (s : ℂ) * deriv g s) = fun s : ℝ ↦
        2 * c * (s : ℂ) ^ 2 * Complex.regularizedHGFun 0 {ν + 2} (c * (s : ℂ) ^ 2) :=
      funext fun s ↦ by rw [(hdg s).deriv]; ring
    exact hrg ▸ isBigO_pow_hg_c (2 * c) (ν + 2) c
  have hF_eq : ∀ x : ℝ, 0 < x → F x = A * ((x : ℂ) ^ ν * g x) := fun x hx ↦ by
    dsimp only [F, A, g, c]
    rw [Complex.besselI_def, show (x : ℂ) / 2 = (1 / 2 : ℂ) * (x : ℂ) by ring,
      mul_cpow_ofReal_pos_c hhalf hx, mul_pow, div_eq_mul_inv]; ring
  have hD1 : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ F x ∧
      (x : ℂ) * deriv F x = A * ((x : ℂ) ^ ν * (ν * g x + (x : ℂ) * deriv g x)) := fun x hx ↦ by
    have hev : F =ᶠ[𝓝 x] fun s : ℝ ↦ A * ((s : ℂ) ^ ν * g s) := by
      filter_upwards [eventually_gt_nhds hx] with s hs using hF_eq s hs
    have hpow_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ ν) (ν * (x : ℂ) ^ (ν - 1)) x := by
      simpa [mul_one] using
        ((hasDerivAt_id (x : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal
    have hd := ((hpow_d.mul (hdg x)).const_mul A).congr_of_eventuallyEq hev
    have hxpow : (x : ℂ) * (x : ℂ) ^ (ν - 1) = (x : ℂ) ^ ν := by
      conv_rhs => rw [show ν = 1 + (ν - 1) by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    exact ⟨hd.differentiableAt, by
      rw [hd.deriv, (hdg x).deriv]; linear_combination A * ν * g x * hxpow⟩
  have hpow_O : (fun x : ℝ ↦ (x : ℂ) ^ ν) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx ν, hν_re, rpow_zero, norm_one]
  have mul_O {h : ℝ → ℂ} (hh : h =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ))) :
      (fun x : ℝ ↦ A * ((x : ℂ) ^ ν * h x)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ)) := by
    simpa using (hpow_O.mul hh).const_mul_left A
  exact ⟨fun x hx ↦ (hD1 x hx).1,
    (mul_O hg0).congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hF_eq x hx).symm)
      (Eventually.of_forall fun _ ↦ rfl),
    (mul_O ((hg0.const_mul_left ν).add hg1)).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hD1 x hx).2.symm)
      (Eventually.of_forall fun _ ↦ rfl)⟩

private lemma besselKImagLeadCoeff_eq_neg_pi_div {τ : ℝ} (hτ : τ ≠ 0) :
    besselKImagLeadCoeff τ = -(π / (sinh (π * τ) * sqrt (π * τ / sinh (π * τ)))) := by
  have hden := mul_sinh_pi_mul_pos hτ
  have hq := pi_mul_div_sinh_pi_mul_pos hτ
  have hsh_ne : sinh (π * τ) ≠ 0 := sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero hτ)
  have hsq_eq : (sinh (π * τ) * sqrt (π * τ / sinh (π * τ))) ^ 2 = π * τ * sinh (π * τ) := by
    rw [mul_pow, sq_sqrt hq.le]; field_simp [hsh_ne]
  have hsqrt_abs : sqrt (π / (τ * sinh (π * τ))) =
      π / |sinh (π * τ) * sqrt (π * τ / sinh (π * τ))| := by
    have hpos : 0 < π / |sinh (π * τ) * sqrt (π * τ / sinh (π * τ))| :=
      div_pos pi_pos (abs_pos.mpr (mul_ne_zero hsh_ne (sqrt_pos.mpr hq).ne'))
    rw [← sqrt_sq hpos.le]; congr 1; rw [div_pow, sq_abs, hsq_eq]; field_simp [pi_pos.ne', hden.ne']
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · have hneg : sinh (π * τ) * sqrt (π * τ / sinh (π * τ)) < 0 :=
      mul_neg_of_neg_of_pos (sinh_neg_iff.mpr (mul_neg_of_pos_of_neg pi_pos hlt)) (sqrt_pos.mpr hq)
    rw [besselKImagLeadCoeff_of_neg hlt, hsqrt_abs, abs_of_neg hneg]; ring
  · have hpos : 0 < sinh (π * τ) * sqrt (π * τ / sinh (π * τ)) :=
      mul_pos (sinh_pos_iff.mpr (mul_pos pi_pos hgt)) (sqrt_pos.mpr hq)
    rw [besselKImagLeadCoeff_of_pos hgt, hsqrt_abs, abs_of_pos hpos]

private lemma ofReal_besselKImagAsymp_eq {τ x : ℝ} (hτ : τ ≠ 0) (hx : 0 < x) :
    (besselKImagAsymp τ x : ℂ) =
      ((π : ℂ) / (2 * Complex.I * (sinh (π * τ) : ℂ))) *
        ((1 / 2 : ℂ) ^ (-Complex.I * (τ : ℂ)) / Complex.Gamma (1 + (-Complex.I * (τ : ℂ))) *
            (x : ℂ) ^ (-Complex.I * (τ : ℂ)) -
          (1 / 2 : ℂ) ^ (Complex.I * (τ : ℂ)) / Complex.Gamma (1 + Complex.I * (τ : ℂ)) *
            (x : ℂ) ^ (Complex.I * (τ : ℂ))) := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hpow : ∀ μ : ℝ, (1 / 2 : ℂ) ^ (Complex.I * (μ : ℂ)) * (x : ℂ) ^ (Complex.I * (μ : ℂ)) =
      Complex.exp (Complex.I * ((μ * log (x / 2) : ℝ) : ℂ)) := fun μ ↦ by
    rw [← mul_cpow_ofReal_pos_c (by norm_num : (1 / 2 : ℂ) ≠ 0) hx,
      show (1 / 2 : ℂ) * (x : ℂ) = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx2.ne'),
      ← Complex.ofReal_log hx2.le]
    congr 1; push_cast; ring
  set M : ℝ := sqrt (π * τ / sinh (π * τ))
  have hM_ne : (M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (pi_mul_div_sinh_pi_mul_pos hτ)).ne'
  set phi : ℝ := besselKImagPhase τ
  set theta : ℝ := τ * log (x / 2) - phi
  have hterm1 : (1 / 2 : ℂ) ^ (-Complex.I * (τ : ℂ)) /
      Complex.Gamma (1 + (-Complex.I * (τ : ℂ))) * (x : ℂ) ^ (-Complex.I * (τ : ℂ)) =
      (M : ℂ)⁻¹ * Complex.exp (-((theta : ℂ) * Complex.I)) := by
    have hp := hpow (-τ)
    push_cast at hp
    rw [show (-Complex.I * (τ : ℂ)) = Complex.I * -(τ : ℂ) by ring,
      show (1 : ℂ) + Complex.I * -(τ : ℂ) = 1 - Complex.I * (τ : ℂ) by ring,
      Complex.Gamma_one_sub_I_mul_eq_polar hτ, div_eq_mul_inv, mul_inv]
    calc (1 / 2 : ℂ) ^ (Complex.I * -(τ : ℂ)) *
          ((M : ℂ)⁻¹ * (Complex.exp (-Complex.I * (phi : ℂ)))⁻¹) *
          (x : ℂ) ^ (Complex.I * -(τ : ℂ))
        = (M : ℂ)⁻¹ * ((Complex.exp (-Complex.I * (phi : ℂ)))⁻¹ *
            ((1 / 2 : ℂ) ^ (Complex.I * -(τ : ℂ)) * (x : ℂ) ^ (Complex.I * -(τ : ℂ)))) := by
          ring
      _ = (M : ℂ)⁻¹ * (Complex.exp (Complex.I * (phi : ℂ)) *
            Complex.exp (Complex.I * (-(τ : ℂ) * (log (x / 2) : ℂ)))) := by
          rw [← Complex.exp_neg, neg_mul, neg_neg, hp]
      _ = (M : ℂ)⁻¹ * Complex.exp (-((theta : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 2; dsimp only [theta]; push_cast; ring
  have hterm2 : (1 / 2 : ℂ) ^ (Complex.I * (τ : ℂ)) / Complex.Gamma (1 + Complex.I * (τ : ℂ)) *
      (x : ℂ) ^ (Complex.I * (τ : ℂ)) =
      (M : ℂ)⁻¹ * Complex.exp ((theta : ℂ) * Complex.I) := by
    rw [Complex.Gamma_one_add_I_mul_eq_polar hτ, div_eq_mul_inv, mul_inv]
    calc (1 / 2 : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ((M : ℂ)⁻¹ * (Complex.exp (Complex.I * (phi : ℂ)))⁻¹) *
          (x : ℂ) ^ (Complex.I * (τ : ℂ))
        = (M : ℂ)⁻¹ * ((Complex.exp (Complex.I * (phi : ℂ)))⁻¹ *
            ((1 / 2 : ℂ) ^ (Complex.I * (τ : ℂ)) * (x : ℂ) ^ (Complex.I * (τ : ℂ)))) := by
          ring
      _ = (M : ℂ)⁻¹ * (Complex.exp (-(Complex.I * (phi : ℂ))) *
            Complex.exp (Complex.I * ((τ * log (x / 2) : ℝ) : ℂ))) := by
          rw [← Complex.exp_neg, hpow τ]
      _ = (M : ℂ)⁻¹ * Complex.exp ((theta : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; dsimp only [theta]; push_cast; ring
  have hsin_exp : Complex.exp (-((theta : ℂ) * Complex.I)) - Complex.exp ((theta : ℂ) * Complex.I) =
      -2 * Complex.I * (sin theta : ℂ) := by
    rw [show -((theta : ℂ) * Complex.I) = ((-theta : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast; ring
  have hsh_ne : (sinh (π * τ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero hτ))
  rw [hterm1, hterm2, ← mul_sub, hsin_exp, besselKImagAsymp_def,
    besselKImagLeadCoeff_eq_neg_pi_div hτ]
  change (((-(π / (sinh (π * τ) * M)) * sin theta : ℝ)) : ℂ) = _
  push_cast; field_simp [hM_ne, hsh_ne, Complex.I_ne_zero]

private lemma ofReal_besselKImagRemainder_eq {τ x : ℝ} (hτ : τ ≠ 0) (hx : 0 < x) :
    (besselKImagRemainder τ x : ℂ) =
      ((π : ℂ) / (2 * Complex.I * (sinh (π * τ) : ℂ))) *
        ((Complex.besselI (-Complex.I * (τ : ℂ)) (x : ℂ) -
            (1 / 2 : ℂ) ^ (-Complex.I * (τ : ℂ)) /
              Complex.Gamma (1 + (-Complex.I * (τ : ℂ))) * (x : ℂ) ^ (-Complex.I * (τ : ℂ))) -
          (Complex.besselI (Complex.I * (τ : ℂ)) (x : ℂ) -
            (1 / 2 : ℂ) ^ (Complex.I * (τ : ℂ)) /
              Complex.Gamma (1 + Complex.I * (τ : ℂ)) * (x : ℂ) ^ (Complex.I * (τ : ℂ)))) := by
  rw [besselKImagRemainder_def, Complex.ofReal_sub,
    PaperLib.Complex.besselKImag_eq_sub_besselI hx hτ, ofReal_besselKImagAsymp_eq hτ hx]
  push_cast; ring

/-- Small-argument remainder bound for `Real.besselKImag`: for `τ ≠ 0`,
`besselKImagRemainder τ x = O(x ^ 2)` as `x → 0⁺`. -/
theorem isBigO_besselKImagRemainder_nhdsGT_zero {τ : ℝ} (hτ : τ ≠ 0) :
    besselKImagRemainder τ =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ)) := by
  obtain ⟨_, hn0, _⟩ := besselI_sub_lead_pair_of_re_zero (ν := -Complex.I * (τ : ℂ)) (by simp)
  obtain ⟨_, hp0, _⟩ := besselI_sub_lead_pair_of_re_zero (ν := Complex.I * (τ : ℂ)) (by simp)
  set C : ℂ := (π : ℂ) / (2 * Complex.I * (sinh (π * τ) : ℂ))
  exact Complex.isBigO_ofReal_left.mp (((hn0.sub hp0).const_mul_left C).congr'
    (eventually_nhdsWithin_of_forall fun x hx ↦ (ofReal_besselKImagRemainder_eq hτ hx).symm)
    (Eventually.of_forall fun _ ↦ rfl))

/-- Small-argument `x ∂_x`-derivative bound for `Real.besselKImagRemainder`: for `τ ≠ 0`,
`x * deriv (besselKImagRemainder τ) x = O(x ^ 2)` as `x → 0⁺`. -/
theorem isBigO_mul_deriv_besselKImagRemainder_nhdsGT_zero {τ : ℝ} (hτ : τ ≠ 0) :
    (fun x : ℝ ↦ x * deriv (besselKImagRemainder τ) x) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 : ℝ)) := by
  let F : ℂ → ℝ → ℂ := fun μ x ↦
    Complex.besselI μ (x : ℂ) - (1 / 2 : ℂ) ^ μ / Complex.Gamma (1 + μ) * (x : ℂ) ^ μ
  obtain ⟨hdn, _, hn1⟩ := besselI_sub_lead_pair_of_re_zero (ν := -Complex.I * (τ : ℂ)) (by simp)
  obtain ⟨hdp, _, hp1⟩ := besselI_sub_lead_pair_of_re_zero (ν := Complex.I * (τ : ℂ)) (by simp)
  set C : ℂ := (π : ℂ) / (2 * Complex.I * (sinh (π * τ) : ℂ))
  have hderiv_eq : ∀ x : ℝ, 0 < x → ((x * deriv (besselKImagRemainder τ) x : ℝ) : ℂ) =
      C * ((x : ℂ) * deriv (F (-Complex.I * (τ : ℂ))) x -
        (x : ℂ) * deriv (F (Complex.I * (τ : ℂ))) x) := fun x hx ↦ by
    have hdiff : HasDerivAt (fun s : ℝ ↦ C * (F (-Complex.I * (τ : ℂ)) s -
        F (Complex.I * (τ : ℂ)) s))
        (C * (deriv (F (-Complex.I * (τ : ℂ))) x - deriv (F (Complex.I * (τ : ℂ))) x)) x :=
      (((hdn x hx).hasDerivAt).sub ((hdp x hx).hasDerivAt)).const_mul C
    have hev : (fun s : ℝ ↦ (C * (F (-Complex.I * (τ : ℂ)) s -
        F (Complex.I * (τ : ℂ)) s)).re) =ᶠ[𝓝 x] besselKImagRemainder τ := by
      filter_upwards [eventually_gt_nhds hx] with s hs
      rw [← ofReal_besselKImagRemainder_eq hτ hs, Complex.ofReal_re]
    have him_ev : (fun s : ℝ ↦ (C * (F (-Complex.I * (τ : ℂ)) s -
        F (Complex.I * (τ : ℂ)) s)).im) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds hx] with s hs
      rw [← ofReal_besselKImagRemainder_eq hτ hs, Complex.ofReal_im]
    have hre_d := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiff).congr_of_eventuallyEq hev.symm
    have him_zero : (C * (deriv (F (-Complex.I * (τ : ℂ))) x -
        deriv (F (Complex.I * (τ : ℂ))) x)).im = 0 :=
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdiff).congr_of_eventuallyEq
        him_ev.symm).unique (hasDerivAt_const x (0 : ℝ))
    have hre_eq : ((deriv (besselKImagRemainder τ) x : ℝ) : ℂ) =
        C * (deriv (F (-Complex.I * (τ : ℂ))) x - deriv (F (Complex.I * (τ : ℂ))) x) := by
      rw [hre_d.deriv]; exact Complex.ext rfl him_zero.symm
    push_cast; rw [hre_eq]; ring
  exact Complex.isBigO_ofReal_left.mp (((hn1.sub hp1).const_mul_left C).congr'
    (eventually_nhdsWithin_of_forall fun x hx ↦ (hderiv_eq x hx).symm)
    (Eventually.of_forall fun _ ↦ rfl))

private lemma hasDerivAt_besselKImagAsymp (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselKImagAsymp τ)
      (besselKImagLeadCoeff τ * τ / x * cos (τ * log (x / 2) - besselKImagPhase τ)) x := by
  have hlog : HasDerivAt (fun s : ℝ ↦ log (s / 2)) x⁻¹ x :=
    (((hasDerivAt_id' x).div_const (2 : ℝ)).log (half_pos hx).ne').congr_deriv
      (by field_simp [hx.ne'])
  exact (((hasDerivAt_sin _).comp x ((hlog.const_mul τ).sub_const _)).const_mul
    (besselKImagLeadCoeff τ)).congr_deriv (by ring)

/-- Exact radial derivative decomposition for rescaled `r ↦ Real.besselKImag τ (κ * r)` at
`0 < κ` and `0 < r`. -/
theorem mul_deriv_besselKImag_mul_eq (τ : ℝ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    r * deriv (fun s : ℝ ↦ besselKImag τ (κ * s)) r =
      besselKImagLeadCoeff τ * τ * cos (τ * log (κ * r / 2) - besselKImagPhase τ) +
        (κ * r) * deriv (besselKImagRemainder τ) (κ * r) := by
  have hκr : 0 < κ * r := mul_pos hκ hr
  have hK_diff : DifferentiableAt ℝ (besselKImag τ) (κ * r) :=
    (hasDerivAt_besselKImag τ hκr).differentiableAt
  have hk_comp : HasDerivAt (fun s : ℝ ↦ besselKImag τ (κ * s))
      (κ * deriv (besselKImag τ) (κ * r)) r :=
    (hK_diff.hasDerivAt.comp r (by simpa using (hasDerivAt_id' r).const_mul κ)).congr_deriv
      (mul_comm _ _)
  have hrem_deriv : deriv (besselKImagRemainder τ) (κ * r) =
      deriv (besselKImag τ) (κ * r) -
        besselKImagLeadCoeff τ * τ / (κ * r) * cos (τ * log (κ * r / 2) - besselKImagPhase τ) := by
    rw [show besselKImagRemainder τ = fun s ↦ besselKImag τ s - besselKImagAsymp τ s from
      funext (besselKImagRemainder_def τ)]
    exact (hK_diff.hasDerivAt.sub (hasDerivAt_besselKImagAsymp τ hκr)).deriv
  rw [hk_comp.deriv, hrem_deriv]; field_simp [hκr.ne']; ring

/-- Rescaled small-argument derivative error bound for `r ↦ Real.besselKImag τ (κ * r)`: for
`τ ≠ 0` and `0 < κ`, `r ∂_r K_{i τ}(κ r)` equals its leading cosine term up to `O(r ^ 2)` as
`r → 0⁺`. -/
theorem isBigO_mul_deriv_besselKImag_mul_sub_nhdsGT_zero {τ κ : ℝ} (hτ : τ ≠ 0) (hκ : 0 < κ) :
    (fun r : ℝ ↦ r * deriv (fun s : ℝ ↦ besselKImag τ (κ * s)) r -
      besselKImagLeadCoeff τ * τ * cos (τ * log (κ * r / 2) - besselKImagPhase τ)) =O[𝓝[>] 0]
      (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
  have htend : Tendsto (fun r : ℝ ↦ κ * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (((continuous_const_mul κ).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)),
        eventually_nhdsWithin_of_forall fun _ hr ↦ mul_pos hκ hr⟩
  have hpow : (fun r : ℝ ↦ (κ * r) ^ (2 : ℝ)) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
    refine IsBigO.of_bound (κ ^ 2) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [rpow_two, rpow_two, mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg κ) (sq_nonneg r)),
      Real.norm_of_nonneg (sq_nonneg r)]
  refine (((isBigO_mul_deriv_besselKImagRemainder_nhdsGT_zero hτ).comp_tendsto htend).trans
    hpow).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_apply]; linarith [mul_deriv_besselKImag_mul_eq τ hκ hr]

end Real

end
