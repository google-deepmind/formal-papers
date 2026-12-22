module

public import PaperLib.Analysis.SpecialFunctions.Mehler

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

/-!
# Complex Complementary Error Function, Integral Representations, and Strand Bounds

This module defines the complex complementary error function `Complex.erfc z = 1 - Complex.erf z`,
establishes its basic symmetry, entireness, real-axis compatibility, and Schwarz reflection
identities, derives path and improper half-line integral representations, and proves Strand's 1965
right-half-plane modulus estimates and positivity of `Re (erf z)` in the sector
`√(2 / π) < z.re` with `|z.im| ≤ z.re`.

## Main declarations

* `Complex.erfc`, `Complex.erfc_def`, `Complex.erfc_zero`, `Complex.erfc_neg`,
  `Complex.hasDerivAt_erfc`, `Complex.deriv_erfc`, `Complex.differentiable_erfc`,
  `Complex.analyticAt_erfc`, `Complex.analyticOnNhd_erfc`, `Complex.continuous_erfc`,
  `Complex.erfc_ofReal`: definition, symmetries, derivative, entireness, and real compatibility.
* `Complex.erf_conj`, `Complex.erfc_conj`, `Complex.erf_conj_re`, `Complex.erfc_conj_re`:
  Schwarz reflection identities for `Complex.erf` and `Complex.erfc`.
* `Complex.erf_sub_erf_eq_integral_of_hasDerivAt`, `Complex.erf_eq_integral_segment`,
  `Complex.integrableOn_exp_neg_add_ofReal_sq`, `Complex.tendsto_erf_add_ofReal_atTop`,
  `Complex.tendsto_erfc_add_ofReal_atTop`, `Complex.erfc_eq_integral_Ioi`:
  path integral, segment integral, horizontal-ray limits, and improper half-line integral.
* `Complex.norm_erfc_le_exp_im_sq_mul_erfc_re`, `Complex.norm_erfc_lt_exp_div_of_re_pos`,
  `Complex.norm_erfc_lt_strand`, `Complex.norm_erfc_lt_one_of_re_gt_sqrt_two_div_pi`,
  `Complex.re_erf_pos_of_re_gt_sqrt_two_div_pi`: Strand's 1965 modulus bounds and sector
  real-part positivity of `Complex.erf`.
* `Complex.norm_erfc_one_add_I_lt_strand`, `Complex.not_norm_erfc_lt_one_at_zero`,
  `Complex.one_lt_norm_erfc_neg_one`: concrete non-tautology and sharpness witnesses.

## References

* Yossi Lonke, *The real part of the complementary error function*, arXiv:2101.07369 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Definition, symmetry, derivatives, entireness, and real compatibility -/

/-- The complex complementary error function, `erfc z = 1 - erf z`. -/
def erfc (z : ℂ) : ℂ := 1 - erf z

/-- Defining formula for `Complex.erfc`. -/
theorem erfc_def (z : ℂ) : erfc z = 1 - erf z := rfl

/-- Value of `Complex.erfc` at the origin: `erfc 0 = 1`. -/
@[simp, grind =]
theorem erfc_zero : erfc 0 = 1 := by
  simp [erfc_def]

/-- Reflection symmetry of `Complex.erfc`: `erfc (-z) = 2 - erfc z`. -/
@[simp, grind =]
theorem erfc_neg (z : ℂ) : erfc (-z) = 2 - erfc z := by
  rw [erfc_def, erfc_def, erf_neg]
  ring

/-- Complex derivative of `Complex.erfc`: `(d/dz) erfc z = -((2 / √π) * exp (-z ^ 2))`. -/
theorem hasDerivAt_erfc (z : ℂ) :
    HasDerivAt erfc (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2))) z := by
  rw [funext erfc_def]
  exact (hasDerivAt_erf z).const_sub 1

/-- `deriv` form of the complex derivative of `Complex.erfc`. -/
@[simp]
theorem deriv_erfc :
    deriv erfc = fun z : ℂ ↦ -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2)) :=
  funext fun z ↦ (hasDerivAt_erfc z).deriv

/-- `Complex.erfc` is complex differentiable on all of `ℂ`. -/
theorem differentiable_erfc : Differentiable ℂ erfc :=
  fun z ↦ (hasDerivAt_erfc z).differentiableAt

/-- `Complex.erfc` is complex analytic at every point `z : ℂ`. -/
theorem analyticAt_erfc (z : ℂ) : AnalyticAt ℂ erfc z := by
  rw [funext erfc_def]
  exact analyticAt_const.sub (analyticAt_erf z)

/-- `Complex.erfc` is entire (`AnalyticOnNhd ℂ erfc Set.univ`). -/
theorem analyticOnNhd_erfc : AnalyticOnNhd ℂ erfc Set.univ :=
  fun z _ ↦ analyticAt_erfc z

/-- `Complex.erfc` is continuous on all of `ℂ`. -/
@[fun_prop]
theorem continuous_erfc : Continuous erfc :=
  differentiable_erfc.continuous

/-- On the real axis, `Complex.erfc` agrees with `TauCeti.Real.erfc`. -/
@[simp, grind =]
theorem erfc_ofReal (x : ℝ) : erfc (x : ℂ) = (TauCeti.Real.erfc x : ℂ) := by
  rw [erfc_def, erf_ofReal, TauCeti.Real.erfc_def]
  push_cast
  rfl

/-! ### Schwarz reflection identities -/

/-- Schwarz reflection for `Complex.erf`: `erf (conj z) = conj (erf z)`. -/
theorem erf_conj (z : ℂ) : erf (starRingEnd ℂ z) = starRingEnd ℂ (erf z) := by
  rw [erf_def, erf_def, map_mul, ← Complex.star_def, tsum_star]
  have hcoeff : star (2 / Real.sqrt Real.pi : ℂ) = (2 / Real.sqrt Real.pi : ℂ) := by
    rw [Complex.star_def]
    exact_mod_cast Complex.conj_ofReal (2 / Real.sqrt Real.pi)
  rw [hcoeff]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Complex.star_def]
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_ofNat]

/-- Schwarz reflection for `Complex.erfc`: `erfc (conj z) = conj (erfc z)`. -/
theorem erfc_conj (z : ℂ) : erfc (starRingEnd ℂ z) = starRingEnd ℂ (erfc z) := by
  rw [erfc_def, erfc_def, map_sub, map_one, erf_conj]

/-- Real part invariance of `Complex.erf` under conjugation: `(erf (conj z)).re = (erf z).re`. -/
theorem erf_conj_re (z : ℂ) : (erf (starRingEnd ℂ z)).re = (erf z).re := by
  rw [erf_conj, Complex.conj_re]

/-- Real part invariance of `Complex.erfc` under conjugation:
`(erfc (conj z)).re = (erfc z).re`. -/
theorem erfc_conj_re (z : ℂ) : (erfc (starRingEnd ℂ z)).re = (erfc z).re := by
  rw [erfc_conj, Complex.conj_re]

/-! ### Path and improper half-line integral representations -/

/-- Path integral formula for differences of `Complex.erf` along a continuous piecewise
differentiable curve `γ : ℝ → ℂ` on `[a, b]` with `a ≤ b`. -/
theorem erf_sub_erf_eq_integral_of_hasDerivAt {a b : ℝ} {γ γ' : ℝ → ℂ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b)) (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t ↦ γ' t * Complex.exp (-γ t ^ 2)) volume a b) :
    erf (γ b) - erf (γ a) =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in a..b, γ' t * Complex.exp (-γ t ^ 2) := by
  have hcont' : ContinuousOn (erf ∘ γ) (Set.Icc a b) :=
    differentiable_erf.continuous.comp_continuousOn hcont
  have hderiv' : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (erf ∘ γ)
        ((2 / Real.sqrt Real.pi : ℂ) * (γ' t * Complex.exp (-γ t ^ 2))) t := by
    intro t ht
    refine ((hasDerivAt_erf (γ t)).scomp t (hderiv t ht)).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont' hderiv'
    (hint.const_mul (2 / Real.sqrt Real.pi : ℂ))
  rw [← intervalIntegral.integral_const_mul]
  exact hftc.symm

/-- Segment integral representation of `Complex.erf`:
`erf z = (2 / √π) * ∫ t in 0..1, z * exp (-(t * z) ^ 2)`. -/
theorem erf_eq_integral_segment (z : ℂ) :
    erf z =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in (0 : ℝ)..1, z * Complex.exp (-((t : ℂ) * z) ^ 2) := by
  have h := erf_sub_erf_eq_integral_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (γ := fun t : ℝ ↦ (t : ℂ) * z) (γ' := fun _ ↦ z) zero_le_one
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
    (fun t _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z)
    ((by fun_prop : Continuous fun t : ℝ ↦ z * Complex.exp (-((t : ℂ) * z) ^ 2)).intervalIntegrable
      0 1)
  simpa using h

private lemma re_neg_add_ofReal_sq (z : ℂ) (t : ℝ) :
    (-(z + (t : ℂ)) ^ 2).re = z.im ^ 2 - (z.re + t) ^ 2 := by
  rw [Complex.neg_re, sq, Complex.mul_re]
  simp
  ring

private lemma norm_exp_neg_add_ofReal_sq (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-(z + (t : ℂ)) ^ 2)‖ = Real.exp (z.im ^ 2) * Real.exp (-(z.re + t) ^ 2) := by
  rw [Complex.norm_exp, re_neg_add_ofReal_sq, sub_eq_add_neg, Real.exp_add]

/-- The shifted Gaussian integrand `t ↦ exp (-(z + t) ^ 2)` is integrable on `(a, ∞)` for every
`z : ℂ` and `a : ℝ`. -/
theorem integrableOn_exp_neg_add_ofReal_sq (z : ℂ) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z + t) ^ 2)) (Set.Ioi a) := by
  have hreal : Integrable (fun t : ℝ ↦ Real.exp (z.im ^ 2) * Real.exp (-(z.re + t) ^ 2)) := by
    have h0 := (integrable_exp_neg_mul_sq (b := 1) one_pos).comp_add_left z.re
    refine (h0.const_mul (Real.exp (z.im ^ 2))).congr (Eventually.of_forall fun t ↦ ?_)
    simp [add_comm]
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ)) ^ 2) := by fun_prop
  refine (hreal.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)).integrableOn
  rw [norm_exp_neg_add_ofReal_sq]

/-- Horizontal-ray limit of `Complex.erf`: `erf (z + t) → 1` as `t → +∞` for every `z : ℂ`. -/
theorem tendsto_erf_add_ofReal_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ erf (z + t)) atTop (𝓝 1) := by
  have hdiff_bound : ∀ t : ℝ,
      ‖erf (z + t) - erf ((z.re + t : ℝ) : ℂ)‖ ≤
        (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by
    intro t
    let γ : ℝ → ℂ := fun u ↦ ((z.re + t : ℝ) : ℂ) + (u : ℂ) * ((z.im : ℂ) * I)
    let γ' : ℝ → ℂ := fun _ ↦ (z.im : ℂ) * I
    have hcont : ContinuousOn γ (Set.Icc 0 1) := by
      dsimp only [γ]; fun_prop
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ (γ' u) u := fun u _ ↦ by
      simpa [γ, γ'] using
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const ((z.im : ℂ) * I)).const_add
          ((z.re + t : ℝ) : ℂ)
    have hint : IntervalIntegrable (fun u ↦ γ' u * Complex.exp (-γ u ^ 2)) volume 0 1 :=
      (by dsimp only [γ, γ']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hseg := erf_sub_erf_eq_integral_of_hasDerivAt zero_le_one hcont hderiv hint
    have hγ0 : γ 0 = ((z.re + t : ℝ) : ℂ) := by simp [γ]
    have hγ1 : γ 1 = z + (t : ℂ) := by
      apply Complex.ext <;> simp [γ]
    rw [hγ1, hγ0] at hseg
    have hbound_u : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖γ' u * Complex.exp (-γ u ^ 2)‖ ≤ |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by
      intro u hu
      let w : ℂ := (z.re : ℂ) + ((u * z.im : ℝ) : ℂ) * I
      have hw : γ u = w + (t : ℂ) := by
        dsimp only [γ, w]; push_cast; ring
      have hw_re : w.re = z.re := by simp [w]
      have hw_im : w.im = u * z.im := by simp [w]
      have hnorm_exp : ‖Complex.exp (-γ u ^ 2)‖ =
          Real.exp ((u * z.im) ^ 2) * Real.exp (-(z.re + t) ^ 2) := by
        rw [hw, norm_exp_neg_add_ofReal_sq, hw_re, hw_im]
      have hnorm_γ' : ‖γ' u‖ = |z.im| := by
        simp [γ']
      rw [norm_mul, hnorm_γ', hnorm_exp]
      have hu2 : (u * z.im) ^ 2 ≤ z.im ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ hu.1.le hu.2)
      have hexp_le : Real.exp ((u * z.im) ^ 2) * Real.exp (-(z.re + t) ^ 2) ≤
          Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add]
        gcongr
      exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2)) fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        exact hbound_u u hu
    rw [sub_zero, abs_one, mul_one] at hnorm_int
    rw [hseg, norm_mul,
      show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
    calc
      2 / Real.sqrt Real.pi * ‖∫ u in (0 : ℝ)..1, γ' u * Complex.exp (-γ u ^ 2)‖
          ≤ 2 / Real.sqrt Real.pi * (|z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2)) :=
            mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = 2 / Real.sqrt Real.pi * |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by ring
  have hmaj_zero :
      Tendsto (fun t : ℝ ↦
        (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2))
        atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ ↦ z.re + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop z.re tendsto_id
    have hsq : Tendsto (fun t : ℝ ↦ (z.re + t) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd
    have hexp_arg : Tendsto (fun t : ℝ ↦ z.im ^ 2 - (z.re + t) ^ 2) atTop atBot := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsq)
    simpa using (Real.tendsto_exp_atBot.comp hexp_arg).const_mul (2 / Real.sqrt Real.pi * |z.im|)
  have hdiff_zero :
      Tendsto (fun t : ℝ ↦ erf (z + t) - erf ((z.re + t : ℝ) : ℂ)) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall hdiff_bound) hmaj_zero
  have hreal_one : Tendsto (fun t : ℝ ↦ erf ((z.re + t : ℝ) : ℂ)) atTop (𝓝 1) := by
    simp_rw [erf_ofReal]
    have hadd : Tendsto (fun t : ℝ ↦ z.re + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop z.re tendsto_id
    exact (Complex.continuous_ofReal.tendsto 1).comp (TauCeti.Real.tendsto_erf_atTop.comp hadd)
  have hsum := hdiff_zero.add hreal_one
  rw [zero_add] at hsum
  exact hsum.congr fun t ↦ sub_add_cancel _ _

/-- Horizontal-ray limit of `Complex.erfc`: `erfc (z + t) → 0` as `t → +∞` for every `z : ℂ`. -/
theorem tendsto_erfc_add_ofReal_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ erfc (z + t)) atTop (𝓝 0) := by
  rw [funext fun t : ℝ ↦ erfc_def (z + (t : ℂ))]
  have h : Tendsto (fun t : ℝ ↦ (1 : ℂ) - erf (z + (t : ℂ))) atTop (𝓝 ((1 : ℂ) - 1)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_erf_add_ofReal_atTop z)
  rw [sub_self] at h
  exact h

/-- Improper half-line integral representation of `Complex.erfc`:
`erfc z = (2 / √π) * ∫ t in Set.Ioi 0, exp (-(z + t) ^ 2)` for every `z : ℂ`. -/
theorem erfc_eq_integral_Ioi (z : ℂ) :
    erfc z =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + t) ^ 2) := by
  let F : ℝ → ℂ := fun t ↦ -(Real.sqrt Real.pi / 2 : ℂ) * erfc (z + (t : ℂ))
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-(z + (t : ℂ)) ^ 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ z + (u : ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
    have herfc : HasDerivAt (fun u : ℝ ↦ erfc (z + (u : ℂ)))
        (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(z + (t : ℂ)) ^ 2))) t := by
      simpa [Function.comp_def, smul_eq_mul] using (hasDerivAt_erfc (z + (t : ℂ))).scomp t hlin
    refine (herfc.const_mul (-(Real.sqrt Real.pi / 2 : ℂ))).congr_deriv ?_
    field_simp [hpi]
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_erfc_add_ofReal_atTop z).const_mul (-(Real.sqrt Real.pi / 2 : ℂ))
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ)) ^ 2)) (Set.Ioi 0) :=
    integrableOn_exp_neg_add_ofReal_sq z 0
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [heq]
  simp only [F, ofReal_zero, add_zero, zero_sub, neg_mul, neg_neg]
  field_simp [hpi]

/-! ### Strand's 1965 estimate and complex tail bounds -/

/-- Global imaginary-shift bound for `Complex.erfc`:
`‖erfc z‖ ≤ Real.exp (z.im ^ 2) * TauCeti.Real.erfc z.re`. -/
theorem norm_erfc_le_exp_im_sq_mul_erfc_re (z : ℂ) :
    ‖erfc z‖ ≤ Real.exp (z.im ^ 2) * TauCeti.Real.erfc z.re := by
  have hnorm_pref : ‖(2 / Real.sqrt Real.pi : ℂ)‖ = 2 / Real.sqrt Real.pi := by
    rw [show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  have hint_trans :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(z.re + t) ^ 2) =
        Real.sqrt Real.pi / 2 * TauCeti.Real.erfc z.re := by
    let e := MeasurableEquiv.addLeft z.re
    have hmp : MeasurePreserving e volume volume :=
      measurePreserving_add_left (volume : Measure ℝ) z.re
    have hpre : e ⁻¹' Set.Ioi z.re = Set.Ioi (0 : ℝ) := by
      ext t
      simp [e]
    have hchg := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Set.Ioi z.re)
    rw [hpre] at hchg
    simpa [e, TauCeti.Real.integral_Ioi_exp_neg_sq z.re] using hchg
  calc
    ‖erfc z‖ = ‖(2 / Real.sqrt Real.pi : ℂ)‖ *
        ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ)) ^ 2)‖ := by
          rw [erfc_eq_integral_Ioi z, norm_mul]
    _ ≤ (2 / Real.sqrt Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-(z + (t : ℂ)) ^ 2)‖ := by
          rw [hnorm_pref]
          exact mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _)
            (by positivity)
    _ = (2 / Real.sqrt Real.pi) *
        (Real.exp (z.im ^ 2) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(z.re + t) ^ 2)) := by
          simp_rw [norm_exp_neg_add_ofReal_sq, MeasureTheory.integral_const_mul]
    _ = Real.exp (z.im ^ 2) * TauCeti.Real.erfc z.re := by
          rw [hint_trans]
          have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hpi_ne]

/-- Right-half-plane Gaussian tail bound for `Complex.erfc`: for `0 < z.re`,
`‖erfc z‖ < Real.exp (z.im ^ 2 - z.re ^ 2) / (z.re * Real.sqrt Real.pi)`. -/
theorem norm_erfc_lt_exp_div_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖erfc z‖ < Real.exp (z.im ^ 2 - z.re ^ 2) / (z.re * Real.sqrt Real.pi) := by
  have h1 := norm_erfc_le_exp_im_sq_mul_erfc_re z
  have h2 := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hz
  simp only [mul_zero, zero_add, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
    TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at h2
  have h3 : Real.exp (z.im ^ 2) * TauCeti.Real.erfc z.re <
      Real.exp (z.im ^ 2) * (Real.exp (-z.re ^ 2) / (Real.sqrt Real.pi * z.re)) :=
    mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
  refine (h1.trans_lt h3).trans_eq ?_
  rw [mul_div_assoc', ← Real.exp_add, ← sub_eq_add_neg, mul_comm (Real.sqrt Real.pi) z.re]

/-- **Strand's 1965 complex complementary error function estimate**: for `0 < x` and `y : ℝ`,
`‖erfc (x + y * I)‖ < Real.exp (y ^ 2 - x ^ 2) / (x * Real.sqrt Real.pi) *`
`Real.sqrt (1 + y ^ 2 / x ^ 2)`. -/
theorem norm_erfc_lt_strand {x y : ℝ} (hx : 0 < x) :
    ‖erfc (x + y * I)‖ <
      Real.exp (y ^ 2 - x ^ 2) / (x * Real.sqrt Real.pi) * Real.sqrt (1 + y ^ 2 / x ^ 2) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hbase := norm_erfc_lt_exp_div_of_re_pos (z := z) (by simpa [hz_re] using hx)
  rw [hz_re, hz_im] at hbase
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + y ^ 2 / x ^ 2) := by
    rw [Real.one_le_sqrt]
    exact le_add_of_nonneg_right (by positivity)
  have hpos : 0 < Real.exp (y ^ 2 - x ^ 2) / (x * Real.sqrt Real.pi) := by positivity
  exact hbase.trans_le (le_mul_of_one_le_right hpos.le hsqrt)

/-- Sector contraction bound: if `√(2 / π) < z.re` and `|z.im| ≤ z.re`, then `‖erfc z‖ < 1`. -/
theorem norm_erfc_lt_one_of_re_gt_sqrt_two_div_pi {z : ℂ}
    (hre : Real.sqrt (2 / Real.pi) < z.re) (hle : |z.im| ≤ z.re) :
    ‖erfc z‖ < 1 := by
  have hz_pos : 0 < z.re := lt_trans (Real.sqrt_pos.mpr (by positivity)) hre
  have hlt := norm_erfc_lt_exp_div_of_re_pos hz_pos
  have hsq : z.im ^ 2 ≤ z.re ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos hz_pos])
  have hexp : Real.exp (z.im ^ 2 - z.re ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (sub_nonpos.mpr hsq)
  have hden : 1 < z.re * Real.sqrt Real.pi := by
    have h1 : Real.sqrt (2 / Real.pi) * Real.sqrt Real.pi = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ Real.pi_ne_zero]
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
  exact hlt.trans_le ((div_le_one (by positivity)).mpr (hexp.trans hden.le))

/-- Sector real-part positivity of `Complex.erf`: if `√(2 / π) < z.re` and `|z.im| ≤ z.re`, then
`0 < (erf z).re`. -/
theorem re_erf_pos_of_re_gt_sqrt_two_div_pi {z : ℂ}
    (hre : Real.sqrt (2 / Real.pi) < z.re) (hle : |z.im| ≤ z.re) :
    0 < (erf z).re := by
  have hnorm := norm_erfc_lt_one_of_re_gt_sqrt_two_div_pi hre hle
  have hre_erfc : (erfc z).re < 1 := (Complex.re_le_norm (erfc z)).trans_lt hnorm
  rw [show erf z = 1 - erfc z by rw [erfc_def]; ring, Complex.sub_re, Complex.one_re]
  linarith

/-! ### Non-tautology and sharpness witnesses -/

/-- Concrete Strand evaluation witness at `z = 1 + I`: `‖erfc (1 + I)‖ < 1 / √π * √2`. -/
theorem norm_erfc_one_add_I_lt_strand :
    ‖erfc (1 + I)‖ < 1 / Real.sqrt Real.pi * Real.sqrt 2 := by
  have h := norm_erfc_lt_strand (x := 1) (y := 1) one_pos
  norm_num at h
  simpa [one_div] using h

/-- Origin sharpness witness: the strict contraction `‖erfc z‖ < 1` fails at `z = 0` (even though
`|0.im| ≤ 0.re`). -/
theorem not_norm_erfc_lt_one_at_zero : ¬ ‖erfc 0‖ < 1 := by
  simp

/-- Left-half-plane sharpness witness: `‖erfc (-1)‖ > 1`. -/
theorem one_lt_norm_erfc_neg_one : 1 < ‖erfc (-1)‖ := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, erfc_ofReal, Complex.norm_real,
    Real.norm_eq_abs]
  have herfc : 1 < TauCeti.Real.erfc (-1) := by
    rw [TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]
    linarith [TauCeti.Real.erf_pos one_pos]
  exact herfc.trans_le (le_abs_self _)

end Complex

end
