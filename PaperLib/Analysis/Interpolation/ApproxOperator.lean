/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.ApproxBilateral

/-!
# Quasi-Abelian Operator Interpolation and Parameter Monotonicity

Building on `PaperLib.Analysis.Interpolation.ApproxBilateral`, this module establishes
quasi-Abelian operator interpolation and parameter monotonicity for Peetre–Sparr approximation
scales and Lions–Peetre `K_∞`/`K_2` scales:

1. **Quasi-Abelian operator interpolation**: `approxScaleENorm_map_le` and
   `kTwoMethodENorm_map_le`.
2. **Secondary exponent monotonicity**: `approxScaleENorm_le_of_exponent_le` and
   `approxScaleSubgroup_mono_secondary`.
3. **Primary parameter monotonicity under continuous embedding `A₁ ↪ A₀`**:
   `kInfMethodENorm_mono_of_embed` and `approxScaleSubgroup_mono_primary`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Interpolation.GroupCouple.approxScaleENorm_map_le`,
  `Interpolation.GroupCouple.kTwoMethodENorm_map_le`
* `Interpolation.GroupCouple.approxScaleENorm_le_of_exponent_le`,
  `Interpolation.GroupCouple.approxScaleSubgroup_mono_secondary`
* `Interpolation.GroupCouple.kInfMethodENorm_mono_of_embed`,
  `Interpolation.GroupCouple.approxScaleSubgroup_mono_primary`

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.4, §3.10, §3.11, and §7.1.
* J. Peetre and G. Sparr, *Interpolation of normed Abelian groups*, Ann. Mat. Pura Appl. (4)
  92 (1972), 217–262.
* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Interpolation

/-! ### 1. Multiplicative Haar measure helpers -/

private lemma lintegral_comp_mul_left_multHaar {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ t, f (c * t) ∂TauCeti.multHaar = ∫⁻ t, f t ∂TauCeti.multHaar := by
  conv_rhs => rw [← TauCeti.map_multHaar_mul_left hc]
  exact (lintegral_map hf (measurable_const_mul c)).symm

private lemma lintegral_comp_rpow_multHaar {lam : ℝ} (hlam : lam ≠ 0) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t, f (t ^ lam) ∂TauCeti.multHaar =
      ENNReal.ofReal |lam|⁻¹ * ∫⁻ s, f s ∂TauCeti.multHaar := by
  have hmap : TauCeti.multHaar.map (fun t : ℝ ↦ t ^ lam) =
      ENNReal.ofReal |lam|⁻¹ • TauCeti.multHaar := by
    have hcomp : (fun t : ℝ ↦ t ^ lam) ∘ Real.exp = Real.exp ∘ (lam * ·) := by
      ext u; simp [← Real.exp_mul, mul_comm]
    rw [← TauCeti.map_volume_exp,
      Measure.map_map (measurable_id'.pow_const lam) Real.measurable_exp, hcomp,
      ← Measure.map_map Real.measurable_exp (measurable_const_mul lam),
      Real.map_volume_mul_left hlam, Measure.map_smul, abs_inv]
    exact Real.measurable_exp.aemeasurable
  rw [← lintegral_map hf (measurable_id'.pow_const lam), hmap, lintegral_smul_measure,
    smul_eq_mul]

private lemma lintegral_Iic_rpow_multHaar_ar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iic a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ α * α⁻¹) := by
  have h1 : ∫⁻ u in Iic (1 : ℝ), ENNReal.ofReal (u ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Iic (by fun_prop) Real.measurable_exp,
      show Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 from by ext x; simp [Real.exp_le_one_iff]]
    simp_rw [fun x : ℝ ↦ show ENNReal.ofReal (Real.exp x ^ α) =
      ENNReal.ofReal (Real.exp (α * x)) by rw [← Real.exp_mul, mul_comm]]
    exact TauCeti.lintegral_Iic_ofReal_exp_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Iic (by fun_prop) (measurable_const_mul a),
    show (a * ·) ⁻¹' Iic a = Iic 1 from by ext u; simp [mul_le_iff_le_one_right ha]]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Iic 1),
      ENNReal.ofReal ((a * u) ^ α) = ENNReal.ofReal (a ^ α) * ENNReal.ofReal (u ^ α) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_Iio_rpow_multHaar_ar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iio a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ α * α⁻¹) := by
  rw [setLIntegral_congr (Iio_ae_eq_Iic' (multHaar_singleton a))]
  exact lintegral_Iic_rpow_multHaar_ar ha hα

private lemma lintegral_Ioi_rpow_neg_multHaar_ar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ (-α) * α⁻¹) := by
  let f : ℝ → ℝ≥0∞ := (Iio a⁻¹).indicator (fun s ↦ ENNReal.ofReal (s ^ α))
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)).indicator measurableSet_Iio
  rw [← lintegral_indicator measurableSet_Ioi]
  have hcongr : ∀ᵐ t ∂TauCeti.multHaar,
      (Ioi a).indicator (fun t ↦ ENNReal.ofReal (t ^ (-α))) t = f (t ^ (-1 : ℝ)) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    dsimp [f]; rw [Real.rpow_neg_one]
    by_cases hta : a < t
    · rw [indicator_of_mem hta,
        indicator_of_mem (show t⁻¹ < a⁻¹ from (inv_lt_inv₀ ht ha).mpr hta),
        Real.inv_rpow ht.le, Real.rpow_neg ht.le]
    · rw [indicator_of_notMem hta,
        indicator_of_notMem (fun h ↦ hta ((inv_lt_inv₀ ht ha).mp h))]
  rw [lintegral_congr_ae hcongr, lintegral_comp_rpow_multHaar (by norm_num : (-1 : ℝ) ≠ 0) hf,
    abs_neg, abs_one, inv_one, ENNReal.ofReal_one, one_mul, lintegral_indicator measurableSet_Iio,
    lintegral_Iio_rpow_multHaar_ar (inv_pos.mpr ha) hα, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]

private lemma ofReal_rpow_mul_rpow {t a p : ℝ} (ht : 0 < t) (hp : 0 < p) (x : ℝ≥0∞) :
    (ENNReal.ofReal (t ^ a) * x) ^ p = ENNReal.ofReal (t ^ (p * a)) * x ^ p := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le, mul_comm a p]

namespace GroupCouple

section OperatorAndMonotonicity

/-! ### 2. Quasi-Abelian operator interpolation -/

private lemma le_mul_iInf_decomp {A₀ A₁ : Type*} {P : A₀ → A₁ → Prop}
    {g : A₀ → A₁ → ℝ≥0∞} {c X : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (h : ∀ a₀ a₁, P a₀ a₁ → X ≤ c * g a₀ a₁) :
    X ≤ c * ⨅ (a₀ : A₀) (a₁ : A₁) (_ : P a₀ a₁), g a₀ a₁ := by
  rw [← ENNReal.div_le_iff' hc0 hctop]
  exact le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hp ↦
    (ENNReal.div_le_iff' hc0 hctop).mpr (h a₀ a₁ hp)

private lemma rpow_inv_lintegral_le_mul {p : ℝ} (hp : 0 < p) {c I J : ℝ≥0∞}
    (h : I ≤ c ^ p * J) : I ^ (1 / p) ≤ c * J ^ (1 / p) := by
  refine (ENNReal.rpow_le_rpow h (one_div_pos.mpr hp).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma scale_method_map_le {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    {a κ : ℝ} (hκ : 0 < κ) {C₀ q : ℝ≥0∞}
    (hpt : ∀ {t : ℝ}, 0 < t →
      ENNReal.ofReal (t ^ a) * F t ≤ C₀ * (ENNReal.ofReal ((κ * t) ^ a) * G (κ * t))) :
    (if q = 0 then 0
     else if q = ∞ then ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ a) * F t
     else (∫⁻ t, (ENNReal.ofReal (t ^ a) * F t) ^ q.toReal ∂TauCeti.multHaar) ^ (1 / q.toReal)) ≤
      C₀ * (if q = 0 then 0
       else if q = ∞ then ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ a) * G t
       else (∫⁻ t, (ENNReal.ofReal (t ^ a) * G t) ^ q.toReal ∂TauCeti.multHaar) ^
         (1 / q.toReal)) := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [ENNReal.top_ne_zero, ↓reduceIte]
    exact iSup₂_le fun t (ht : 0 < t) ↦ (hpt ht).trans
      (mul_le_mul_of_nonneg_left (le_iSup₂_of_le (κ * t) (mul_pos hκ ht) le_rfl) zero_le)
  · simp only [hq0, hqtop, ↓reduceIte]
    set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq0 hqtop
    refine rpow_inv_lintegral_le_mul hp ?_
    have hmeas : Measurable (fun r : ℝ ↦ (ENNReal.ofReal (r ^ a) * G r) ^ p) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const a)).mul hG).pow_const p
    rw [← lintegral_const_mul _ hmeas, ← lintegral_comp_mul_left_multHaar hκ
        (fun r ↦ C₀ ^ p * (ENNReal.ofReal (r ^ a) * G r) ^ p) (hmeas.const_mul _)]
    refine lintegral_mono_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]; exact ENNReal.rpow_le_rpow (hpt ht) hp.le

/-- **Quasi-Abelian operator interpolation for `approxScaleENorm`**: if
`T : C.SumType →+ D.SumType` intertwines `T₀ : A₀ → B₀` and `T₁ : A₁ → B₁` with
`‖T₀ a₀‖ ≤ κ₀ * ‖a₀‖` and `‖T₁ a₁‖ ≤ κ₁ * ‖a₁‖` (`0 < κ₀, κ₁`), then
`D.approxScaleENorm s τ (T u) ≤ ENNReal.ofReal (κ₀ ^ s * κ₁) * C.approxScaleENorm s τ u`
for all `s : ℝ` and `τ : ℝ≥0∞`. -/
theorem approxScaleENorm_map_le {A₀ A₁ V B₀ B₁ W : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    [AddCommGroup B₀] [Norm B₀] [AddCommGroup B₁] [Norm B₁] [AddCommGroup W]
    {C : GroupCouple A₀ A₁ V} {D : GroupCouple B₀ B₁ W}
    (T : C.SumType →+ D.SumType) {T₀ : A₀ → B₀} {T₁ : A₁ → B₁}
    (hT₀ : ∀ a₀, T (C.fstToSum a₀) = D.fstToSum (T₀ a₀))
    (hT₁ : ∀ a₁, T (C.sndToSum a₁) = D.sndToSum (T₁ a₁))
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (h₀ : ∀ a₀, ‖T₀ a₀‖ ≤ κ₀ * ‖a₀‖) (h₁ : ∀ a₁, ‖T₁ a₁‖ ≤ κ₁ * ‖a₁‖)
    (s : ℝ) (τ : ℝ≥0∞) (u : C.SumType) :
    D.approxScaleENorm s τ (T u) ≤
      ENNReal.ofReal (κ₀ ^ s * κ₁) * C.approxScaleENorm s τ u := by
  have hk1_0 : ENNReal.ofReal κ₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hκ₁).ne'
  have hE : ∀ t : ℝ, D.eFunctional t (T u) ≤ ENNReal.ofReal κ₁ * C.eFunctional (κ₀⁻¹ * t) u := by
    intro t; rw [C.eFunctional_def]
    refine le_mul_iInf_decomp hk1_0 ENNReal.ofReal_ne_top fun a₀ a₁ hu ↦ ?_
    rw [← ENNReal.div_le_iff' hk1_0 ENNReal.ofReal_ne_top]
    refine le_iInf fun ha₀ ↦ (ENNReal.div_le_iff' hk1_0 ENNReal.ofReal_ne_top).mpr ?_
    have hTu : D.fstToSum (T₀ a₀) + D.sndToSum (T₁ a₁) = T u := by
      rw [← hT₀, ← hT₁, ← map_add, hu]
    have hT0a : ‖T₀ a₀‖ ≤ t :=
      (h₀ a₀).trans
        ((mul_le_mul_of_nonneg_left ha₀ hκ₀.le).trans_eq (mul_inv_cancel_left₀ hκ₀.ne' t))
    refine (D.eFunctional_le_of_decomp hTu hT0a).trans ?_
    rw [← ENNReal.ofReal_mul hκ₁.le]; exact ENNReal.ofReal_le_ofReal (h₁ a₁)
  rw [D.approxScaleENorm_def, C.approxScaleENorm_def]
  refine scale_method_map_le (C.measurable_eFunctional u) (inv_pos.mpr hκ₀) fun {t} ht ↦ ?_
  refine (mul_le_mul_of_nonneg_left (hE t) zero_le).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hκ₀.le s) hκ₁.le),
    Real.mul_rpow (inv_pos.mpr hκ₀).le ht.le, Real.inv_rpow hκ₀.le]
  congr 2; field_simp [(Real.rpow_pos_of_pos hκ₀ s).ne']

/-- **Quasi-Abelian operator interpolation for `kTwoMethodENorm`**: under the same hypotheses,
`D.kTwoMethodENorm θ q (T u) ≤ ENNReal.ofReal (κ₀ ^ (1 - θ) * κ₁ ^ θ) * C.kTwoMethodENorm θ q u`
for all `θ : ℝ` and `q : ℝ≥0∞`. -/
theorem kTwoMethodENorm_map_le {A₀ A₁ V B₀ B₁ W : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    [AddCommGroup B₀] [Norm B₀] [AddCommGroup B₁] [Norm B₁] [AddCommGroup W]
    {C : GroupCouple A₀ A₁ V} {D : GroupCouple B₀ B₁ W}
    (T : C.SumType →+ D.SumType) {T₀ : A₀ → B₀} {T₁ : A₁ → B₁}
    (hT₀ : ∀ a₀, T (C.fstToSum a₀) = D.fstToSum (T₀ a₀))
    (hT₁ : ∀ a₁, T (C.sndToSum a₁) = D.sndToSum (T₁ a₁))
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (h₀ : ∀ a₀, ‖T₀ a₀‖ ≤ κ₀ * ‖a₀‖) (h₁ : ∀ a₁, ‖T₁ a₁‖ ≤ κ₁ * ‖a₁‖)
    (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) :
    D.kTwoMethodENorm θ q (T u) ≤
      ENNReal.ofReal (κ₀ ^ (1 - θ) * κ₁ ^ θ) * C.kTwoMethodENorm θ q u := by
  have hK : ∀ {t : ℝ}, 0 ≤ t →
      D.kTwoFunctional t (T u) ≤ ENNReal.ofReal κ₀ * C.kTwoFunctional ((κ₁ / κ₀) * t) u := by
    intro t ht; rw [C.kTwoFunctional_def]
    refine le_mul_iInf_decomp (ENNReal.ofReal_pos.mpr hκ₀).ne' ENNReal.ofReal_ne_top
      fun a₀ a₁ hu ↦ ?_
    have hTu : D.fstToSum (T₀ a₀) + D.sndToSum (T₁ a₁) = T u := by
      rw [← hT₀, ← hT₁, ← map_add, hu]
    refine (D.kTwoFunctional_le_of_decomp hTu).trans ?_
    rw [← ENNReal.ofReal_mul hκ₀.le]; refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_left ht, max_eq_left (mul_nonneg (div_pos hκ₁ hκ₀).le ht),
      show κ₀ * Real.sqrt (‖a₀‖ ^ 2 + (κ₁ / κ₀ * t * ‖a₁‖) ^ 2) =
        Real.sqrt (κ₀ ^ 2 * (‖a₀‖ ^ 2 + (κ₁ / κ₀ * t * ‖a₁‖) ^ 2)) by
        rw [Real.sqrt_mul (sq_nonneg κ₀), Real.sqrt_sq hκ₀.le]]
    have hT₁a : t * ‖T₁ a₁‖ ≤ κ₀ * (κ₁ / κ₀ * t * ‖a₁‖) :=
      (mul_le_mul_of_nonneg_left (h₁ a₁) ht).trans_eq (by field_simp [hκ₀.ne'])
    refine Real.sqrt_le_sqrt ((add_le_add
      (pow_le_pow_left₀ (D.quasi₀.norm_nonneg _) (h₀ a₀) 2)
      (pow_le_pow_left₀ (mul_nonneg ht (D.quasi₁.norm_nonneg _)) hT₁a 2)).trans_eq (by ring))
  rw [D.kTwoMethodENorm_def, C.kTwoMethodENorm_def]
  refine scale_method_map_le (C.measurable_kTwoFunctional u) (div_pos hκ₁ hκ₀) fun {t} ht ↦ ?_
  refine (mul_le_mul_of_nonneg_left (hK ht.le) zero_le).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hκ₀.le _) (Real.rpow_nonneg hκ₁.le _)),
    Real.mul_rpow (div_pos hκ₁ hκ₀).le ht.le, Real.div_rpow hκ₁.le hκ₀.le,
    Real.rpow_sub hκ₀, Real.rpow_one, Real.rpow_neg hκ₀.le, Real.rpow_neg hκ₁.le]
  congr 2; field_simp [(Real.rpow_pos_of_pos hκ₀ θ).ne', (Real.rpow_pos_of_pos hκ₁ θ).ne']

/-! ### 3. Secondary and primary parameter monotonicity -/

section Monotonicity

variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-- **Secondary exponent monotonicity on `approxScaleENorm`**: for `s > 0` and
`0 < τ₁ ≤ τ₂ ≤ ∞`, `C.approxScaleENorm s τ₂ u ≤ c * C.approxScaleENorm s τ₁ u` with
`c = (τ₁.toReal * s) ^ (τ₁.toReal⁻¹ - τ₂.toReal⁻¹)` (understanding `∞.toReal⁻¹ = 0`). -/
theorem approxScaleENorm_le_of_exponent_le {s : ℝ} (hs : 0 < s) {τ₁ τ₂ : ℝ≥0∞} (hτ₁ : τ₁ ≠ 0)
    (hτ₁₂ : τ₁ ≤ τ₂) (u : C.SumType) :
    C.approxScaleENorm s τ₂ u ≤
      ENNReal.ofReal (if τ₁ = ∞ then 1
        else if τ₂ = ∞ then (τ₁.toReal * s) ^ τ₁.toReal⁻¹
        else (τ₁.toReal * s) ^ (τ₁.toReal⁻¹ - τ₂.toReal⁻¹)) *
        C.approxScaleENorm s τ₁ u := by
  rcases eq_or_ne τ₁ ∞ with rfl | hτ₁top
  · obtain rfl : τ₂ = ∞ := top_unique hτ₁₂; simp
  have hτ₂ : τ₂ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hτ₁) hτ₁₂).ne'
  set p₁ := τ₁.toReal; have hp₁ : 0 < p₁ := ENNReal.toReal_pos hτ₁ hτ₁top
  have hp₁s : 0 < p₁ * s := mul_pos hp₁ hs
  rcases eq_or_ne τ₂ ∞ with rfl | hτ₂top
  · simp only [hτ₁top, ↓reduceIte]; rw [C.approxScaleENorm_eq_strict hs ∞ u]
    simp only [ENNReal.top_ne_zero, ↓reduceIte]
    exact iSup₂_le fun t (ht : 0 < t) ↦ by
      simpa [hτ₁top] using C.eFunctionalStrict_le_approxScaleENorm hs hτ₁ ht u
  · simp only [hτ₁top, hτ₂top, ↓reduceIte]
    set p₂ := τ₂.toReal; have hp₂ : 0 < p₂ := ENNReal.toReal_pos hτ₂ hτ₂top
    rcases eq_or_lt_of_le (ENNReal.toReal_mono hτ₂top hτ₁₂) with hp_eq | hp_lt
    · obtain rfl : τ₁ = τ₂ := by rwa [← ENNReal.toReal_eq_toReal_iff' hτ₁top hτ₂top]
      dsimp [p₁, p₂]; simp
    · have hdiff : 0 < p₂ - p₁ := sub_pos.mpr hp_lt
      rw [C.approxScaleENorm_eq_strict hs τ₂ u, C.approxScaleENorm_eq_strict hs τ₁ u]
      simp only [hτ₁, hτ₁top, hτ₂, hτ₂top, ↓reduceIte]
      let f : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r u
      let I₁ := ∫⁻ r, f r ^ p₁ ∂TauCeti.multHaar
      have hJ : ∀ t : ℝ, 0 < t → f t ≤ ENNReal.ofReal ((p₁ * s) ^ p₁⁻¹) * I₁ ^ (1 / p₁) := by
        intro t ht; have h1 := C.eFunctionalStrict_le_approxScaleENorm hs hτ₁ ht u
        rw [C.approxScaleENorm_eq_strict hs τ₁ u] at h1; simpa [hτ₁, hτ₁top, I₁, f] using h1
      have hmeas₁ : Measurable (fun r : ℝ ↦ f r ^ p₁) :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
          (C.measurable_eFunctionalStrict u)).pow_const p₁
      have hlin : ∫⁻ t, f t ^ p₂ ∂TauCeti.multHaar ≤
          (ENNReal.ofReal ((p₁ * s) ^ p₁⁻¹) * I₁ ^ (1 / p₁)) ^ (p₂ - p₁) * I₁ := by
        dsimp only [I₁]; rw [← lintegral_const_mul _ hmeas₁]; refine lintegral_mono_ae ?_
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        conv_lhs => rw [show p₂ = (p₂ - p₁) + p₁ by ring,
          ENNReal.rpow_add_of_nonneg _ _ hdiff.le hp₁.le]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hJ t ht) hdiff.le) zero_le
      refine (ENNReal.rpow_le_rpow hlin (one_div_pos.mpr hp₂).le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp₂).le,
        ENNReal.mul_rpow_of_nonneg _ _ hdiff.le,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp₂).le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp₁s _), ← Real.rpow_mul hp₁s.le,
        mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (one_div_pos.mpr hp₂).le,
        show p₁⁻¹ * ((p₂ - p₁) * (1 / p₂)) = p₁⁻¹ - p₂⁻¹ by field_simp [hp₁.ne', hp₂.ne'],
        show 1 / p₁ * ((p₂ - p₁) * (1 / p₂)) + 1 / p₂ = 1 / p₁ by
          field_simp [hp₁.ne', hp₂.ne']; ring]

/-- Secondary exponent monotonicity for approximation subgroups (`0 < s`, `0 < τ₁ ≤ τ₂`). -/
theorem approxScaleSubgroup_mono_secondary {s : ℝ} (hs : 0 < s) {τ₁ τ₂ : ℝ≥0∞}
    (hτ₁ : τ₁ ≠ 0) (hτ₁₂ : τ₁ ≤ τ₂) :
    C.approxScaleSubgroup s τ₁ ≤ C.approxScaleSubgroup s τ₂ := fun u hu ↦ by
  rw [C.mem_approxScaleSubgroup_iff] at hu ⊢
  exact (C.approxScaleENorm_le_of_exponent_le hs hτ₁ hτ₁₂ u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)

private lemma kInfFunctional_le_of_embed (ι : A₁ →+ A₀)
    (hι_compat : ∀ a₁, C.embed₀ (ι a₁) = C.embed₁ a₁)
    {M : ℝ} (hM : 0 ≤ M) (hι_bd : ∀ a₁, ‖ι a₁‖ ≤ M * ‖a₁‖) (t : ℝ) (u : C.SumType) :
    C.kInfFunctional t u ≤ ENNReal.ofReal (C.K₀ * (1 + M)) * C.kInfFunctional 1 u := by
  conv_rhs => rw [C.kInfFunctional_def]
  have hKM : 0 < C.K₀ * (1 + M) := mul_pos C.K₀_pos (by linarith)
  refine le_mul_iInf_decomp (ENNReal.ofReal_pos.mpr hKM).ne' ENNReal.ofReal_ne_top
    fun a₀ a₁ hu ↦ ?_
  have hsum' : C.fstToSum (a₀ + ι a₁) + C.sndToSum 0 = u := by
    rw [map_add, map_zero, add_zero, show C.fstToSum (ι a₁) = C.sndToSum a₁ from
      Subtype.ext (by rw [C.coe_fstToSum, C.coe_sndToSum, hι_compat a₁]), hu]
  refine (C.kInfFunctional_le_of_decomp hsum').trans ?_
  simp only [C.quasi₁.norm_zero, ENNReal.ofReal_zero, mul_zero, max_eq_left zero_le,
    ENNReal.ofReal_one, one_mul]
  rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((C.quasi₀.norm_add_le a₀ (ι a₁)).trans ?_)
  have hmax := add_le_add (le_max_left ‖a₀‖ ‖a₁‖)
    (mul_le_mul_of_nonneg_left (le_max_right ‖a₀‖ ‖a₁‖) hM)
  calc C.K₀ * (‖a₀‖ + ‖ι a₁‖) ≤ C.K₀ * (‖a₀‖ + M * ‖a₁‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hι_bd a₁)) C.K₀_pos.le
    _ ≤ C.K₀ * (1 + M) * max ‖a₀‖ ‖a₁‖ :=
        (mul_le_mul_of_nonneg_left hmax C.K₀_pos.le).trans_eq (by ring)

/-- **Primary parameter monotonicity on `kInfMethodENorm`**: if `ι : A₁ →+ A₀` embeds `A₁`
continuously into `A₀` compatibly with `C` (`‖ι a₁‖ ≤ M * ‖a₁‖`), then for `0 < θ₀ < θ₁ < 1` and
`0 < q ≤ ∞`, `C.kInfMethodENorm θ₀ q u ≤ ENNReal.ofReal c * C.kInfMethodENorm θ₁ q u`. -/
theorem kInfMethodENorm_mono_of_embed (ι : A₁ →+ A₀)
    (hι_compat : ∀ a₁, C.embed₀ (ι a₁) = C.embed₁ a₁)
    {M : ℝ} (hM : 0 ≤ M) (hι_bd : ∀ a₁, ‖ι a₁‖ ≤ M * ‖a₁‖)
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    {q : ℝ≥0∞} (hq : q ≠ 0) (u : C.SumType) :
    C.kInfMethodENorm θ₀ q u ≤
      ENNReal.ofReal (if q = ∞ then C.K₀ * (1 + M)
        else (1 + (C.K₀ * (1 + M)) ^ q.toReal * (θ₁ / θ₀)) ^ q.toReal⁻¹) *
        C.kInfMethodENorm θ₁ q u := by
  have hθ₁_pos : 0 < θ₁ := hθ₀.trans hθ₀₁
  have hKM : 0 < C.K₀ * (1 + M) := mul_pos C.K₀_pos (by linarith)
  have h1M : 1 ≤ C.K₀ * (1 + M) := one_le_mul_of_one_le_of_one_le C.one_le_K₀ (by linarith)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [kInfMethodENorm_def, ↓reduceIte, ENNReal.top_ne_zero]
    refine iSup₂_le fun t (ht : 0 < t) ↦ (le_or_gt t 1).elim (fun ht1 ↦ ?_) (fun ht1 ↦ ?_)
    · exact ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_le_neg hθ₀₁.le))) zero_le).trans
        (le_iSup₂_of_le t ht le_rfl)).trans
        (le_mul_of_one_le_left zero_le (by simpa using ENNReal.ofReal_le_ofReal h1M))
    · have hle1 : ENNReal.ofReal (t ^ (-θ₀)) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal
          (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (neg_nonpos.mpr hθ₀.le))
      refine (mul_le_mul hle1 (C.kInfFunctional_le_of_embed ι hι_compat hM hι_bd t u)
        zero_le zero_le).trans ?_
      have hsup : C.kInfFunctional 1 u ≤ ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-θ₁)) *
          C.kInfFunctional t u := by
        calc C.kInfFunctional 1 u
            = ENNReal.ofReal ((1 : ℝ) ^ (-θ₁)) * C.kInfFunctional 1 u := by
              rw [Real.one_rpow, ENNReal.ofReal_one, one_mul]
          _ ≤ ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u :=
              le_iSup₂_of_le (1 : ℝ) one_pos le_rfl
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hsup zero_le
  · simp only [kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
    set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    have hsplit := (lintegral_add_compl (μ := TauCeti.multHaar)
      (fun t ↦ (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p)
      (measurableSet_Iic (a := (1 : ℝ)))).symm
    rw [compl_Iic] at hsplit
    let J := ∫⁻ t, (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar
    have hleft : ∫⁻ t in Iic (1 : ℝ),
          (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar ≤ J := by
      refine (setLIntegral_mono_ae' measurableSet_Iic ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht ht1
      exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_le_neg hθ₀₁.le))) zero_le) hp.le
    have hK1_bd : C.kInfFunctional 1 u ^ p ≤ ENNReal.ofReal (p * θ₁) * J := by
      have hI1 : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(p * θ₁))) ∂TauCeti.multHaar =
          ENNReal.ofReal (p * θ₁)⁻¹ := by
        simpa using lintegral_Ioi_rpow_neg_multHaar_ar one_pos (mul_pos hp hθ₁_pos)
      have h1 : ENNReal.ofReal (p * θ₁)⁻¹ * C.kInfFunctional 1 u ^ p ≤ J := by
        rw [← hI1, ← lintegral_mul_const _ (by fun_prop)]
        refine (setLIntegral_mono_ae' measurableSet_Ioi ?_).trans (setLIntegral_le_lintegral _ _)
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht ht1
        rw [← mul_neg p θ₁, ← ofReal_rpow_mul_rpow ht hp]
        exact ENNReal.rpow_le_rpow
          (mul_le_mul_of_nonneg_left (C.monotone_kInfFunctional u ht1.le) zero_le) hp.le
      calc C.kInfFunctional 1 u ^ p
          = ENNReal.ofReal (p * θ₁) * (ENNReal.ofReal (p * θ₁)⁻¹ * C.kInfFunctional 1 u ^ p) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos hp hθ₁_pos).le,
              mul_inv_cancel₀ (mul_pos hp hθ₁_pos).ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (p * θ₁) * J := mul_le_mul_of_nonneg_left h1 zero_le
    have hright : ∫⁻ t in Ioi (1 : ℝ),
          (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar ≤
        ENNReal.ofReal ((C.K₀ * (1 + M)) ^ p * (θ₁ / θ₀)) * J := by
      have hI0 : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(p * θ₀))) ∂TauCeti.multHaar =
          ENNReal.ofReal (p * θ₀)⁻¹ := by
        simpa using lintegral_Ioi_rpow_neg_multHaar_ar one_pos (mul_pos hp hθ₀)
      have h1 : ∫⁻ t in Ioi (1 : ℝ),
            (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar ≤
          ENNReal.ofReal (p * θ₀)⁻¹ *
            (ENNReal.ofReal ((C.K₀ * (1 + M)) ^ p) * C.kInfFunctional 1 u ^ p) := by
        rw [← ENNReal.ofReal_rpow_of_pos hKM, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ← hI0, ← lintegral_mul_const _ (by fun_prop)]
        refine setLIntegral_mono_ae' measurableSet_Ioi ?_
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht _
        rw [← mul_neg p θ₀, ← ofReal_rpow_mul_rpow ht hp]
        exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left
          (C.kInfFunctional_le_of_embed ι hι_compat hM hι_bd t u) zero_le) hp.le
      calc ∫⁻ t in Ioi (1 : ℝ),
              (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar
          ≤ ENNReal.ofReal (p * θ₀)⁻¹ *
              (ENNReal.ofReal ((C.K₀ * (1 + M)) ^ p) * (ENNReal.ofReal (p * θ₁) * J)) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hK1_bd zero_le) zero_le)
        _ = ENNReal.ofReal ((C.K₀ * (1 + M)) ^ p * (θ₁ / θ₀)) * J := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr (mul_pos hp hθ₀)).le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp [hp.ne', hθ₀.ne']
    have hlin : ∫⁻ t, (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar ≤
        ENNReal.ofReal ((1 + (C.K₀ * (1 + M)) ^ p * (θ₁ / θ₀)) ^ p⁻¹) ^ p * J := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hp.ne', Real.rpow_one,
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
      exact hsplit ▸ add_le_add hleft hright
    simpa only [one_div] using rpow_inv_lintegral_le_mul hp hlin

/-- Primary parameter monotonicity for approximation subgroups when `A₁` embeds continuously
into `A₀`. -/
theorem approxScaleSubgroup_mono_primary (ι : A₁ →+ A₀)
    (hι_compat : ∀ a₁, C.embed₀ (ι a₁) = C.embed₁ a₁)
    {M : ℝ} (hM : 0 ≤ M) (hι_bd : ∀ a₁, ‖ι a₁‖ ≤ M * ‖a₁‖)
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) :
    C.approxScaleSubgroup ((1 - θ₁) / θ₁)
        (if q = ∞ then ∞ else ENNReal.ofReal (θ₁ * q.toReal)) ≤
      C.approxScaleSubgroup ((1 - θ₀) / θ₀)
        (if q = ∞ then ∞ else ENNReal.ofReal (θ₀ * q.toReal)) := by
  rw [C.approxScaleSubgroup_eq_kTwoSubgroup (hθ₀.trans hθ₀₁) hθ₁ hq,
    C.approxScaleSubgroup_eq_kTwoSubgroup hθ₀ (hθ₀₁.trans hθ₁) hq]
  intro u hu; rw [C.mem_kTwoSubgroup_iff] at hu ⊢
  have hI₀ : C.kInfMethodENorm θ₀ q u < ∞ :=
    (C.kInfMethodENorm_mono_of_embed ι hι_compat hM hι_bd hθ₀ hθ₀₁ hθ₁ hq u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((C.kInfMethodENorm_le_kTwoMethodENorm θ₁ q u).trans_lt hu))
  exact (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ₀ q u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₀)

end Monotonicity

end OperatorAndMonotonicity

end GroupCouple

end Interpolation
