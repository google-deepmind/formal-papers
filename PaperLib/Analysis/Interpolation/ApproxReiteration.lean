/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.ApproxBilateral

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lions–Peetre Group Reiteration and Non-Degenerate Real Witness

Building on `PaperLib.Analysis.Interpolation.ApproxBilateral`, this module establishes the
Lions–Peetre group reiteration theorem for approximation scales `ℬ_τ^s(A₀, A₁)` and
`K_2` interpolation scales, together with an explicit non-degenerate witness on `(ℝ, ℝ)`:

1. **Lions–Peetre group reiteration**: `kInfMethodENorm_reiterate_le`,
   `exists_mem_sumType_kInfMethodENorm_le_reiterate`, `approxScaleSubgroup_reiterate`, and
   `kTwoSubgroup_reiterate`.
2. **Non-degenerate witness**: `approxScaleSpace_diag_real_witness` and
   `approxScaleSpace_real_witness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Interpolation.GroupCouple.kInfMethodENorm_reiterate_le`,
  `Interpolation.GroupCouple.exists_mem_sumType_kInfMethodENorm_le_reiterate`,
  `Interpolation.GroupCouple.approxScaleSubgroup_reiterate`,
  `Interpolation.GroupCouple.kTwoSubgroup_reiterate`
* `Interpolation.GroupCouple.approxScaleSpace_diag_real_witness`,
  `Interpolation.GroupCouple.approxScaleSpace_real_witness`

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.4, §3.5, §3.10, §3.11, and §7.1.
* J. Peetre and G. Sparr, *Interpolation of normed Abelian groups*, Ann. Mat. Pura Appl. (4)
  92 (1972), 217–262.
* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Interpolation

/-! ### 1. Multiplicative Haar measure and Tonelli helpers -/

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

private lemma lintegral_Ici_rpow_neg_multHaar_ar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Ici a, ENNReal.ofReal (t ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ (-α) * α⁻¹) := by
  rw [setLIntegral_congr (Ioi_ae_eq_Ici' (multHaar_singleton a)).symm]
  exact lintegral_Ioi_rpow_neg_multHaar_ar ha hα

private lemma ofReal_rpow_mul_rpow {t a p : ℝ} (ht : 0 < t) (hp : 0 < p) (x : ℝ≥0∞) :
    (ENNReal.ofReal (t ^ a) * x) ^ p = ENNReal.ofReal (t ^ (p * a)) * x ^ p := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le, mul_comm a p]

private lemma add_rpow_le_mul {a b : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal (2 ^ p) * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  refine (ENNReal.rpow_le_rpow hmax hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  gcongr
  exact (le_total a b).elim (fun h ↦ by rw [max_eq_right h]; exact le_add_self)
    (fun h ↦ by rw [max_eq_left h]; exact le_self_add)

private lemma rpow_inv_lintegral_le_mul {p : ℝ} (hp : 0 < p) {c I J : ℝ≥0∞}
    (h : I ≤ c ^ p * J) : I ^ (1 / p) ≤ c * J ^ (1 / p) := by
  refine (ENNReal.rpow_le_rpow h (one_div_pos.mpr hp).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma measurable_setLIntegral_rel_multHaar {R : ℝ → ℝ → Prop}
    (hR : MeasurableSet {p : ℝ × ℝ | R p.1 p.2}) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun s : ℝ ↦ ∫⁻ t in {t | R s t}, g t ∂TauCeti.multHaar) := by
  have heq : (fun s : ℝ ↦ ∫⁻ t in {t | R s t}, g t ∂TauCeti.multHaar) = fun s ↦
      ∫⁻ t, ({p : ℝ × ℝ | R p.1 p.2}.indicator (fun p ↦ g p.2)) (s, t)
        ∂TauCeti.multHaar := by
    ext s
    have hpre : MeasurableSet {t : ℝ | R s t} :=
      hR.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hpre]
    rfl
  rw [heq]
  exact ((hg.comp measurable_snd).indicator hR).lintegral_prod_right'

private lemma measurable_setLIntegral_Iic_multHaar {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun s : ℝ ↦ ∫⁻ t in Iic s, g t ∂TauCeti.multHaar) :=
  measurable_setLIntegral_rel_multHaar (R := fun s t ↦ t ≤ s)
    (measurableSet_le measurable_snd measurable_fst) hg

private lemma measurable_setLIntegral_Ioi_multHaar {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun s : ℝ ↦ ∫⁻ t in Ioi s, g t ∂TauCeti.multHaar) :=
  measurable_setLIntegral_rel_multHaar (R := fun s t ↦ s < t)
    (measurableSet_lt measurable_fst measurable_snd) hg

private lemma tonelli_rel_multHaar {R : ℝ → ℝ → Prop}
    (hR : MeasurableSet {p : ℝ × ℝ | R p.1 p.2}) {β α : ℝ} (hα : 0 < α)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hint : ∀ {t : ℝ}, 0 < t → ∫⁻ s in {s | R s t}, ENNReal.ofReal (s ^ β) ∂TauCeti.multHaar =
      ENNReal.ofReal (α⁻¹ * t ^ β)) :
    ∫⁻ s, ENNReal.ofReal (s ^ β) * (∫⁻ t in {t | R s t}, g t ∂TauCeti.multHaar)
      ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ * ∫⁻ t, ENNReal.ofReal (t ^ β) * g t ∂TauCeti.multHaar := by
  let hp : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ β)
  have hpm : Measurable hp := ENNReal.measurable_ofReal.comp (measurable_id'.pow_const β)
  let F : ℝ → ℝ → ℝ≥0∞ :=
    fun s t ↦ {p : ℝ × ℝ | R p.1 p.2}.indicator (fun p ↦ hp p.1 * g p.2) (s, t)
  have hF : Measurable (uncurry F) :=
    ((hpm.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hR
  have hLHS : ∀ s, ∫⁻ t, F s t ∂TauCeti.multHaar =
      hp s * ∫⁻ t in {t | R s t}, g t ∂TauCeti.multHaar := fun s ↦ by
    have hpre : MeasurableSet {t : ℝ | R s t} :=
      hR.preimage (measurable_const.prodMk measurable_id)
    rw [show (fun t ↦ F s t) = {t | R s t}.indicator (fun t ↦ hp s * g t) from
        funext fun t ↦ by by_cases h : R s t <;> simp [F, h],
      lintegral_indicator hpre, lintegral_const_mul _ hg]
  have hRHS : ∀ᵐ t ∂TauCeti.multHaar,
      ∫⁻ s, F s t ∂TauCeti.multHaar = ENNReal.ofReal α⁻¹ * (hp t * g t) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    have hpre : MeasurableSet {s : ℝ | R s t} :=
      hR.preimage (measurable_id.prodMk measurable_const)
    rw [show (fun s ↦ F s t) = {s | R s t}.indicator (fun s ↦ hp s * g t) from
        funext fun s ↦ by by_cases h : R s t <;> simp [F, h],
      lintegral_indicator hpre, lintegral_mul_const _ hpm, hint ht,
      ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), mul_assoc]
  calc ∫⁻ s, hp s * (∫⁻ t in {t | R s t}, g t ∂TauCeti.multHaar) ∂TauCeti.multHaar
      = ∫⁻ s, ∫⁻ t, F s t ∂TauCeti.multHaar ∂TauCeti.multHaar := by simp_rw [hLHS]
    _ = ∫⁻ t, ∫⁻ s, F s t ∂TauCeti.multHaar ∂TauCeti.multHaar :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ENNReal.ofReal α⁻¹ * ∫⁻ t, hp t * g t ∂TauCeti.multHaar := by
        rw [lintegral_congr_ae hRHS]
        exact lintegral_const_mul _ (hpm.mul hg)

private lemma tonelli_Iic_multHaar {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, ENNReal.ofReal (s ^ (-α)) * (∫⁻ t in Iic s, g t ∂TauCeti.multHaar) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ * ∫⁻ t, ENNReal.ofReal (t ^ (-α)) * g t ∂TauCeti.multHaar :=
  tonelli_rel_multHaar (R := fun s t ↦ t ≤ s) (measurableSet_le measurable_snd measurable_fst)
    hα hg (fun {t} ht ↦ by
      rw [show {s | t ≤ s} = Ici t from rfl, lintegral_Ici_rpow_neg_multHaar_ar ht hα, mul_comm])

private lemma tonelli_Ioi_multHaar {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, ENNReal.ofReal (s ^ α) * (∫⁻ t in Ioi s, g t ∂TauCeti.multHaar) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ * ∫⁻ t, ENNReal.ofReal (t ^ α) * g t ∂TauCeti.multHaar :=
  tonelli_rel_multHaar (R := fun s t ↦ s < t) (measurableSet_lt measurable_fst measurable_snd)
    hα hg (fun {t} ht ↦ by
      rw [show {s | s < t} = Iio t from rfl, lintegral_Iio_rpow_multHaar_ar ht hα, mul_comm])

private lemma ofReal_rpow_mul_eq {s a b : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ a) * ENNReal.ofReal (s ^ b) = ENNReal.ofReal (s ^ (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs]

private lemma ofReal_rpow_mul_const_rpow {a b c s : ℝ} (hs : 0 < s) (x : ℝ≥0∞) :
    ENNReal.ofReal (s ^ b) * (ENNReal.ofReal a * (ENNReal.ofReal (s ^ c) * x)) =
      ENNReal.ofReal a * (ENNReal.ofReal (s ^ (b + c)) * x) := by
  rw [mul_left_comm (ENNReal.ofReal (s ^ b)), ← mul_assoc (ENNReal.ofReal (s ^ b)),
    ofReal_rpow_mul_eq hs]

private lemma rpow_neg_mul_self {t α : ℝ} (ht : 0 < t) : t ^ (-α) * t = t ^ (1 - α) := by
  conv_lhs => rhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht, neg_add_eq_sub]

private lemma ofReal_rpow_mul_mul_rpow {s x θ p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * x)) ^ p =
      ENNReal.ofReal (s ^ (p * (1 - θ))) * ENNReal.ofReal x ^ p := by
  rw [ENNReal.ofReal_mul hs.le, ← mul_assoc,
    show ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal s = ENNReal.ofReal (s ^ (1 - θ)) by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), rpow_neg_mul_self hs],
    ofReal_rpow_mul_rpow hs hp]

namespace GroupCouple

/-! ### 2. Lions–Peetre group reiteration -/

section Reiteration

section CoupleHelpers

variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

private lemma kInfFunctional_le_kTwoMethodENorm_top (θ : ℝ) {t : ℝ} (ht : 0 < t) (w : C.SumType) :
    C.kInfFunctional t w ≤ ENNReal.ofReal (t ^ θ) * C.kTwoMethodENorm θ ∞ w := by
  have h1 : ENNReal.ofReal (t ^ (-θ)) * C.kInfFunctional t w ≤ C.kTwoMethodENorm θ ∞ w := by
    rw [C.kTwoMethodENorm_def]; simp only [ENNReal.top_ne_zero, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (C.kInfFunctional_le_kTwoFunctional t w) zero_le).trans
      (le_iSup₂_of_le t ht le_rfl)
  simpa only [← mul_assoc, ofReal_rpow_mul_eq ht, add_neg_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul] using
      mul_le_mul_of_nonneg_left h1 zero_le (a := ENNReal.ofReal (t ^ θ))

private lemma kInfFunctional_fstToSum_decomp_le {t : ℝ} (ht : 0 ≤ t) {u : C.SumType}
    {a₀ : A₀} {a₁ : A₁} (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    C.kInfFunctional t (C.fstToSum a₀) ≤
      ENNReal.ofReal (max C.K₀ C.K₁) * (C.kInfFunctional t u + ENNReal.ofReal (t * ‖a₁‖)) := by
  rw [show C.fstToSum a₀ = u + C.sndToSum (-a₁) by
    rw [← hu, map_neg, add_assoc, add_neg_cancel, add_zero]]
  refine (C.kInfFunctional_add_le t u (C.sndToSum (-a₁))).trans ?_
  gcongr; simpa only [C.quasi₁.norm_neg] using C.kInfFunctional_sndToSum_le ht (-a₁)

private lemma kInfFunctional_sndToSum_decomp_le (t : ℝ) {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    C.kInfFunctional t (C.sndToSum a₁) ≤
      ENNReal.ofReal (max C.K₀ C.K₁) * (C.kInfFunctional t u + ENNReal.ofReal ‖a₀‖) := by
  rw [show C.sndToSum a₁ = u + C.fstToSum (-a₀) by
    rw [← hu, map_neg, add_comm (C.fstToSum a₀), add_assoc, add_neg_cancel, add_zero]]
  refine (C.kInfFunctional_add_le t u (C.fstToSum (-a₀))).trans ?_
  gcongr; simpa only [C.quasi₀.norm_neg] using C.kInfFunctional_fstToSum_le t (-a₀)

private lemma kInfMethodENorm_top_split_le {θ' α : ℝ} {s : ℝ} (hs : 0 < s) (w : C.SumType)
    (B : ℝ≥0∞)
    (hlo : ∀ t : ℝ, 0 < t → t ≤ s →
      ENNReal.ofReal (s ^ α) * (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w) ≤
        ENNReal.ofReal (2 * max C.K₀ C.K₁) * B)
    (hhi : ∀ t : ℝ, s < t →
      ENNReal.ofReal (s ^ α) * (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w) ≤
        ENNReal.ofReal (2 * max C.K₀ C.K₁) * B) :
    ENNReal.ofReal (s ^ α) * C.kInfMethodENorm θ' ∞ w ≤ ENNReal.ofReal (2 * max C.K₀ C.K₁) * B := by
  have hs0 : ENNReal.ofReal (s ^ α) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs α)).ne'
  rw [C.kInfMethodENorm_def]; simp only [↓reduceIte]
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top)]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (le_or_gt t s).elim (hlo t ht) (hhi t)

private lemma fstToSum_kInfMethodENorm_top_le {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀_lt : θ₀ < θ)
    (_hθ1 : θ < 1) {s : ℝ} (hs : 0 < s) {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    ENNReal.ofReal (s ^ (-(θ - θ₀))) * C.kInfMethodENorm θ₀ ∞ (C.fstToSum a₀) ≤
      ENNReal.ofReal (2 * max C.K₀ C.K₁) * (C.kInfMethodENorm θ ∞ u +
        max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖))) := by
  set K := max C.K₀ C.K₁
  have hK1 : 1 ≤ K := C.one_le_K₀.trans (le_max_left _ _)
  have hK2 : 1 ≤ ENNReal.ofReal (2 * K) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  refine C.kInfMethodENorm_top_split_le hs _ _ (fun t ht hts ↦ ?_) (fun t hst ↦ ?_)
  · have hpow_u : s ^ (-(θ - θ₀)) * t ^ (-θ₀) ≤ t ^ (-θ) :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht hts (by linarith))
        (Real.rpow_nonneg ht.le _)).trans_eq (by rw [← Real.rpow_add ht]; congr 1; ring)
    have hpow_1 : s ^ (-(θ - θ₀)) * (t ^ (-θ₀) * t) ≤ s ^ (-θ) * s := by
      rw [rpow_neg_mul_self ht, show s ^ (-θ) * s = s ^ (-(θ - θ₀)) * s ^ (1 - θ₀) by
        rw [rpow_neg_mul_self hs, ← Real.rpow_add hs]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hts (by linarith))
        (Real.rpow_nonneg hs.le _)
    have hterm1 : ENNReal.ofReal (s ^ (-(θ - θ₀)) * t ^ (-θ₀)) * C.kInfFunctional t u ≤
        C.kInfMethodENorm θ ∞ u :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_u) zero_le).trans
        (by rw [C.kInfMethodENorm_def]; simp only [↓reduceIte]; exact le_iSup₂_of_le t ht le_rfl)
    have hterm2 : ENNReal.ofReal (s ^ (-(θ - θ₀)) * (t ^ (-θ₀) * t)) * ENNReal.ofReal ‖a₁‖ ≤
        ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖) := by
      rw [ENNReal.ofReal_mul hs.le, ← mul_assoc (ENNReal.ofReal (s ^ (-θ))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_1) zero_le
    calc ENNReal.ofReal (s ^ (-(θ - θ₀))) *
            (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t (C.fstToSum a₀))
        ≤ ENNReal.ofReal (s ^ (-(θ - θ₀))) * (ENNReal.ofReal (t ^ (-θ₀)) *
            (ENNReal.ofReal K * (C.kInfFunctional t u + ENNReal.ofReal (t * ‖a₁‖)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (C.kInfFunctional_fstToSum_decomp_le ht.le hu) zero_le)
            zero_le
      _ = ENNReal.ofReal K *
            (ENNReal.ofReal (s ^ (-(θ - θ₀)) * t ^ (-θ₀)) * C.kInfFunctional t u +
             ENNReal.ofReal (s ^ (-(θ - θ₀)) * (t ^ (-θ₀) * t)) * ENNReal.ofReal ‖a₁‖) := by
          rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
            ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
            ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
          ring
      _ ≤ ENNReal.ofReal (2 * K) * (C.kInfMethodENorm θ ∞ u +
            max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
              (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖))) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (show K ≤ 2 * K by linarith))
            (add_le_add hterm1 (hterm2.trans (le_max_right _ _))) zero_le zero_le
  · have hpow : s ^ (-(θ - θ₀)) * t ^ (-θ₀) ≤ s ^ (-θ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hst.le
        (neg_nonpos.mpr hθ₀.le)) (Real.rpow_nonneg hs.le _)).trans_eq
        (by rw [← Real.rpow_add hs]; congr 1; ring)
    calc ENNReal.ofReal (s ^ (-(θ - θ₀))) *
            (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t (C.fstToSum a₀))
        ≤ ENNReal.ofReal (s ^ (-(θ - θ₀))) * (ENNReal.ofReal (t ^ (-θ₀)) * ENNReal.ofReal ‖a₀‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (C.kInfFunctional_fstToSum_le t a₀) zero_le) zero_le
      _ = ENNReal.ofReal (s ^ (-(θ - θ₀)) * t ^ (-θ₀)) * ENNReal.ofReal ‖a₀‖ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      _ ≤ ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖ :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) zero_le
      _ ≤ ENNReal.ofReal (2 * K) * (C.kInfMethodENorm θ ∞ u +
            max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
              (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖))) :=
          ((le_max_left _ _).trans le_add_self).trans (le_mul_of_one_le_left zero_le hK2)

private lemma sndToSum_kInfMethodENorm_top_le {θ θ₁ : ℝ} (hθ0 : 0 < θ) (hθ_lt : θ < θ₁)
    (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 < s) {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    ENNReal.ofReal (s ^ (θ₁ - θ)) * C.kInfMethodENorm θ₁ ∞ (C.sndToSum a₁) ≤
      ENNReal.ofReal (2 * max C.K₀ C.K₁) * (C.kInfMethodENorm θ ∞ u +
        max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖))) := by
  set K := max C.K₀ C.K₁
  have hK1 : 1 ≤ K := C.one_le_K₀.trans (le_max_left _ _)
  have hθ₁_pos : 0 < θ₁ := hθ0.trans hθ_lt
  have hK2 : 1 ≤ ENNReal.ofReal (2 * K) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  refine C.kInfMethodENorm_top_split_le hs _ _ (fun t ht hts ↦ ?_) (fun t hst ↦ ?_)
  · have hpow : s ^ (θ₁ - θ) * (t ^ (-θ₁) * t) ≤ s ^ (-θ) * s := by
      rw [rpow_neg_mul_self ht, show s ^ (-θ) * s = s ^ (θ₁ - θ) * s ^ (1 - θ₁) by
        rw [rpow_neg_mul_self hs, ← Real.rpow_add hs]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hts (sub_pos.mpr hθ₁).le)
        (Real.rpow_nonneg hs.le _)
    have hbd : ENNReal.ofReal (s ^ (θ₁ - θ)) *
          (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ≤
        ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (C.kInfFunctional_sndToSum_le ht.le a₁) zero_le) zero_le).trans ?_
      rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul hs.le,
        ← mul_assoc (ENNReal.ofReal (s ^ (-θ))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        ← mul_assoc (ENNReal.ofReal (t ^ (-θ₁))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← mul_assoc (ENNReal.ofReal (s ^ (θ₁ - θ))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) zero_le
    exact (hbd.trans ((le_max_right _ _).trans le_add_self)).trans
      (le_mul_of_one_le_left zero_le hK2)
  · have ht : 0 < t := hs.trans hst
    have hpow_u : s ^ (θ₁ - θ) * t ^ (-θ₁) ≤ t ^ (-θ) :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hst.le (sub_pos.mpr hθ_lt).le)
        (Real.rpow_nonneg ht.le _)).trans_eq (by rw [← Real.rpow_add ht]; congr 1; ring)
    have hpow_0 : s ^ (θ₁ - θ) * t ^ (-θ₁) ≤ s ^ (-θ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hst.le
        (neg_nonpos.mpr hθ₁_pos.le)) (Real.rpow_nonneg hs.le _)).trans_eq
        (by rw [← Real.rpow_add hs]; congr 1; ring)
    have hterm1 : ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * C.kInfFunctional t u ≤
        C.kInfMethodENorm θ ∞ u :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_u) zero_le).trans
        (by rw [C.kInfMethodENorm_def]; simp only [↓reduceIte]; exact le_iSup₂_of_le t ht le_rfl)
    have hterm2 : ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * ENNReal.ofReal ‖a₀‖ ≤
        ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖ := by
      gcongr
    calc ENNReal.ofReal (s ^ (θ₁ - θ)) *
            (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁))
        ≤ ENNReal.ofReal (s ^ (θ₁ - θ)) * (ENNReal.ofReal (t ^ (-θ₁)) *
            (ENNReal.ofReal K * (C.kInfFunctional t u + ENNReal.ofReal ‖a₀‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (C.kInfFunctional_sndToSum_decomp_le t hu) zero_le)
            zero_le
      _ = ENNReal.ofReal K *
            (ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * C.kInfFunctional t u +
             ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * ENNReal.ofReal ‖a₀‖) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]; ring
      _ ≤ ENNReal.ofReal (2 * K) * (C.kInfMethodENorm θ ∞ u +
            max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
              (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖))) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (show K ≤ 2 * K by linarith))
            (add_le_add hterm1 (hterm2.trans (le_max_left _ _))) zero_le zero_le

private lemma lintegral_kInf_decomp_add_rpow {S : Set ℝ} (hS : MeasurableSet S)
    {θ' α p K : ℝ} (hp : 0 < p) (hK : 0 < K) (u w : C.SumType) (c : ℝ≥0∞)
    (hbd : ∀ t : ℝ, 0 < t → t ∈ S →
      ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w ≤
        ENNReal.ofReal K * (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t u +
          ENNReal.ofReal (t ^ α) * c)) :
    ∫⁻ t in S, (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w) ^ p ∂TauCeti.multHaar ≤
      ENNReal.ofReal ((2 * K) ^ p) *
          (∫⁻ t in S, (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar) +
        ENNReal.ofReal ((2 * K) ^ p) * c ^ p *
          ∫⁻ t in S, ENNReal.ofReal (t ^ (p * α)) ∂TauCeti.multHaar := by
  let g_u : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t u) ^ p
  let g_a : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p * α))
  have hg_u : Measurable g_u := ((ENNReal.measurable_ofReal.comp
    (measurable_id'.pow_const (-θ'))).mul (C.measurable_kInfFunctional u)).pow_const p
  have hg_a : Measurable g_a := ENNReal.measurable_ofReal.comp (measurable_id'.pow_const _)
  calc ∫⁻ t in S, (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w) ^ p ∂TauCeti.multHaar
      ≤ ∫⁻ t in S, (ENNReal.ofReal ((2 * K) ^ p) * g_u t +
          ENNReal.ofReal ((2 * K) ^ p) * c ^ p * g_a t) ∂TauCeti.multHaar := by
        refine setLIntegral_mono_ae' hS ?_
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht htS
        refine (ENNReal.rpow_le_rpow (hbd t ht htS) hp.le).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hK]
        refine (mul_le_mul_of_nonneg_left (add_rpow_le_mul hp.le) zero_le).trans_eq ?_
        dsimp [g_u, g_a]
        rw [ofReal_rpow_mul_rpow ht hp,
          ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (t ^ α)) c hp.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
          mul_comm α p, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow hK.le zero_le_two, mul_comm K 2, mul_add]
        ring
    _ = ENNReal.ofReal ((2 * K) ^ p) * (∫⁻ t in S, g_u t ∂TauCeti.multHaar) +
          ENNReal.ofReal ((2 * K) ^ p) * c ^ p * ∫⁻ t in S, g_a t ∂TauCeti.multHaar := by
        rw [lintegral_add_left (hg_u.const_mul _) _, lintegral_const_mul _ hg_u,
          lintegral_const_mul _ hg_a, mul_assoc]

private lemma lintegral_kInf_single_rpow {S : Set ℝ} (hS : MeasurableSet S)
    {θ' α p : ℝ} (hp : 0 < p) (w : C.SumType) (c : ℝ≥0∞)
    (hbd : ∀ t : ℝ, 0 < t → t ∈ S → C.kInfFunctional t w ≤ ENNReal.ofReal (t ^ α) * c) :
    ∫⁻ t in S, (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w) ^ p ∂TauCeti.multHaar ≤
      (∫⁻ t in S, ENNReal.ofReal (t ^ (p * (α - θ'))) ∂TauCeti.multHaar) * c ^ p := by
  refine (setLIntegral_mono_ae' hS ?_).trans_eq
    (lintegral_mul_const (c ^ p) (ENNReal.measurable_ofReal.comp (measurable_id'.pow_const _)))
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht htS
  refine (ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left (hbd t ht htS) zero_le) hp.le).trans_eq ?_
  rw [← mul_assoc, ofReal_rpow_mul_eq ht, ofReal_rpow_mul_rpow ht hp,
    show p * (-θ' + α) = p * (α - θ') by ring]

private lemma kInfMethodENorm_rpow_split (θ' : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (s : ℝ) (w : C.SumType) :
    C.kInfMethodENorm θ' q w ^ q.toReal =
      (∫⁻ t in Iic s,
        (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w) ^ q.toReal ∂TauCeti.multHaar) +
      ∫⁻ t in Ioi s,
        (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t w) ^ q.toReal ∂TauCeti.multHaar := by
  simp only [kInfMethodENorm_def, hq0, hqtop, ↓reduceIte]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (ENNReal.toReal_pos hq0 hqtop).ne', ENNReal.rpow_one,
    ← lintegral_add_compl _ measurableSet_Iic, compl_Iic]

private lemma fstToSum_kInfMethodENorm_rpow_le {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀_lt : θ₀ < θ)
    (_hθ1 : θ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) {s : ℝ} (hs : 0 < s)
    {u : C.SumType} {a₀ : A₀} {a₁ : A₁} (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    ENNReal.ofReal (s ^ (-((θ - θ₀) * q.toReal))) *
        C.kInfMethodENorm θ₀ q (C.fstToSum a₀) ^ q.toReal ≤
      ENNReal.ofReal ((2 * max C.K₀ C.K₁) ^ q.toReal) *
          (ENNReal.ofReal (s ^ (-((θ - θ₀) * q.toReal))) *
            ∫⁻ t in Iic s,
              (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ q.toReal ∂TauCeti.multHaar) +
        ENNReal.ofReal ((2 * max C.K₀ C.K₁) ^ q.toReal * (q.toReal * (1 - θ₀))⁻¹) *
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ q.toReal +
        ENNReal.ofReal (q.toReal * θ₀)⁻¹ *
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ q.toReal := by
  set p := q.toReal; set K := max C.K₀ C.K₁
  have hp : 0 < p := ENNReal.toReal_pos hq0 hqtop
  have hK_pos : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hIic : ∫⁻ t in Iic s,
        (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t (C.fstToSum a₀)) ^ p ∂TauCeti.multHaar ≤
      ENNReal.ofReal ((2 * K) ^ p) *
          (∫⁻ t in Iic s, (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p
            ∂TauCeti.multHaar) +
        ENNReal.ofReal ((2 * K) ^ p * (p * (1 - θ₀))⁻¹) *
          (ENNReal.ofReal (s ^ (p * (1 - θ₀))) * ENNReal.ofReal ‖a₁‖ ^ p) := by
    refine (C.lintegral_kInf_decomp_add_rpow measurableSet_Iic (α := 1 - θ₀) hp hK_pos u _
      (ENNReal.ofReal ‖a₁‖) (fun t ht _ ↦ ?_)).trans_eq ?_
    · refine (mul_le_mul_of_nonneg_left (C.kInfFunctional_fstToSum_decomp_le ht.le hu)
        zero_le).trans_eq ?_
      rw [ENNReal.ofReal_mul ht.le, mul_add, mul_add,
        mul_left_comm (ENNReal.ofReal (t ^ (-θ₀))) (ENNReal.ofReal K),
        mul_left_comm (ENNReal.ofReal (t ^ (-θ₀))) (ENNReal.ofReal K),
        ← mul_assoc (ENNReal.ofReal (t ^ (-θ₀))), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        rpow_neg_mul_self ht, ← mul_add]
    · rw [lintegral_Iic_rpow_multHaar_ar hs (mul_pos hp (by linarith)),
        ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * K) ^ p)]; ring
  have hIoi : ∫⁻ t in Ioi s,
        (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t (C.fstToSum a₀)) ^ p ∂TauCeti.multHaar ≤
      ENNReal.ofReal (s ^ (-(p * θ₀)) * (p * θ₀)⁻¹) * ENNReal.ofReal ‖a₀‖ ^ p := by
    refine (C.lintegral_kInf_single_rpow measurableSet_Ioi (θ' := θ₀) (α := 0) hp _
      (ENNReal.ofReal ‖a₀‖)
      (fun t _ _ ↦ by simpa using C.kInfFunctional_fstToSum_le t a₀)).trans_eq ?_
    simp only [zero_sub, mul_neg]; rw [lintegral_Ioi_rpow_neg_multHaar_ar hs (mul_pos hp hθ₀)]
  refine (mul_le_mul_of_nonneg_left ((C.kInfMethodENorm_rpow_split θ₀ hq0 hqtop s _).trans_le
    (add_le_add hIic hIoi)) zero_le).trans_eq ?_
  rw [mul_add, mul_add,
    show ENNReal.ofReal (s ^ (-((θ - θ₀) * p))) *
        (ENNReal.ofReal ((2 * K) ^ p * (p * (1 - θ₀))⁻¹) *
          (ENNReal.ofReal (s ^ (p * (1 - θ₀))) * ENNReal.ofReal ‖a₁‖ ^ p)) =
      ENNReal.ofReal ((2 * K) ^ p * (p * (1 - θ₀))⁻¹) *
        (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ p by
      rw [ofReal_rpow_mul_mul_rpow hs hp, ofReal_rpow_mul_const_rpow hs]
      congr 2; rw [show -((θ - θ₀) * p) + p * (1 - θ₀) = p * (1 - θ) by ring],
    show ENNReal.ofReal (s ^ (-((θ - θ₀) * p))) *
        (ENNReal.ofReal (s ^ (-(p * θ₀)) * (p * θ₀)⁻¹) * ENNReal.ofReal ‖a₀‖ ^ p) =
      ENNReal.ofReal (p * θ₀)⁻¹ * (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ p by
      rw [ofReal_rpow_mul_rpow hs hp, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        mul_comm (ENNReal.ofReal (s ^ _)) (ENNReal.ofReal (p * θ₀)⁻¹), mul_assoc,
        ofReal_rpow_mul_const_rpow hs]
      congr 2; rw [show -((θ - θ₀) * p) + -(p * θ₀) = p * (-θ) by ring]]
  ring

private lemma sndToSum_kInfMethodENorm_rpow_le {θ θ₁ : ℝ} (hθ0 : 0 < θ) (hθ_lt : θ < θ₁)
    (hθ₁ : θ₁ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) {s : ℝ} (hs : 0 < s)
    {u : C.SumType} {a₀ : A₀} {a₁ : A₁} (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    ENNReal.ofReal (s ^ ((θ₁ - θ) * q.toReal)) *
        C.kInfMethodENorm θ₁ q (C.sndToSum a₁) ^ q.toReal ≤
      ENNReal.ofReal ((2 * max C.K₀ C.K₁) ^ q.toReal) *
          (ENNReal.ofReal (s ^ ((θ₁ - θ) * q.toReal)) *
            ∫⁻ t in Ioi s,
              (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ q.toReal ∂TauCeti.multHaar) +
        ENNReal.ofReal (q.toReal * (1 - θ₁))⁻¹ *
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ q.toReal +
        ENNReal.ofReal ((2 * max C.K₀ C.K₁) ^ q.toReal * (q.toReal * θ₁)⁻¹) *
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ q.toReal := by
  set p := q.toReal; set K := max C.K₀ C.K₁
  have hp : 0 < p := ENNReal.toReal_pos hq0 hqtop
  have hK_pos : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hθ₁_pos : 0 < θ₁ := hθ0.trans hθ_lt
  have hIic : ∫⁻ t in Iic s,
        (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p ∂TauCeti.multHaar ≤
      ENNReal.ofReal (s ^ (p * (1 - θ₁)) * (p * (1 - θ₁))⁻¹) * ENNReal.ofReal ‖a₁‖ ^ p := by
    refine (C.lintegral_kInf_single_rpow measurableSet_Iic (θ' := θ₁) (α := 1) hp _
      (ENNReal.ofReal ‖a₁‖) (fun t ht _ ↦ by
        rw [Real.rpow_one, ← ENNReal.ofReal_mul ht.le]; exact C.kInfFunctional_sndToSum_le ht.le a₁
      )).trans_eq ?_
    rw [lintegral_Iic_rpow_multHaar_ar hs (mul_pos hp (sub_pos.mpr hθ₁))]
  have hIoi : ∫⁻ t in Ioi s,
        (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p ∂TauCeti.multHaar ≤
      ENNReal.ofReal ((2 * K) ^ p) *
          (∫⁻ t in Ioi s, (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ p
            ∂TauCeti.multHaar) +
        ENNReal.ofReal ((2 * K) ^ p * (p * θ₁)⁻¹) *
          (ENNReal.ofReal (s ^ (-(p * θ₁))) * ENNReal.ofReal ‖a₀‖ ^ p) := by
    refine (C.lintegral_kInf_decomp_add_rpow measurableSet_Ioi hp hK_pos u _ (ENNReal.ofReal ‖a₀‖)
      (fun t _ _ ↦ (mul_le_mul_of_nonneg_left (C.kInfFunctional_sndToSum_decomp_le t hu)
        zero_le).trans_eq (by ring))).trans_eq ?_
    rw [show p * (-θ₁) = -(p * θ₁) by ring,
      lintegral_Ioi_rpow_neg_multHaar_ar hs (mul_pos hp hθ₁_pos),
      ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * K) ^ p)]; ring
  refine (mul_le_mul_of_nonneg_left ((C.kInfMethodENorm_rpow_split θ₁ hq0 hqtop s _).trans_le
    (add_le_add hIic hIoi)) zero_le).trans_eq ?_
  rw [mul_add, mul_add,
    show ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) *
        (ENNReal.ofReal (s ^ (p * (1 - θ₁)) * (p * (1 - θ₁))⁻¹) * ENNReal.ofReal ‖a₁‖ ^ p) =
      ENNReal.ofReal (p * (1 - θ₁))⁻¹ *
        (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ p by
      rw [ofReal_rpow_mul_mul_rpow hs hp, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        mul_comm (ENNReal.ofReal (s ^ _)) (ENNReal.ofReal (p * (1 - θ₁))⁻¹), mul_assoc,
        ofReal_rpow_mul_const_rpow hs]
      congr 2; rw [show (θ₁ - θ) * p + p * (1 - θ₁) = p * (1 - θ) by ring],
    show ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) *
        (ENNReal.ofReal ((2 * K) ^ p * (p * θ₁)⁻¹) *
          (ENNReal.ofReal (s ^ (-(p * θ₁))) * ENNReal.ofReal ‖a₀‖ ^ p)) =
      ENNReal.ofReal ((2 * K) ^ p * (p * θ₁)⁻¹) *
        (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ p by
      rw [ofReal_rpow_mul_rpow hs hp, ofReal_rpow_mul_const_rpow hs]
      congr 2; rw [show (θ₁ - θ) * p + -(p * θ₁) = p * (-θ) by ring]]
  ring

private lemma hfin_decomp_reiterate {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (_hη₀ : 0 < η) (_hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0) {u : C.SumType}
    (hu : C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u < ∞)
    {a₀ : A₀} {a₁ : A₁} (ha : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    C.kTwoMethodENorm θ₀ q (C.fstToSum a₀) < ∞ ∧
      C.kTwoMethodENorm θ₁ q (C.sndToSum a₁) < ∞ := by
  set θ := (1 - η) * θ₀ + η * θ₁
  have hθ₀_lt : θ₀ < θ := by dsimp [θ]; nlinarith
  have hθ_lt₁ : θ < θ₁ := by dsimp [θ]; nlinarith
  have hθ0 : 0 < θ := hθ₀.trans hθ₀_lt; have hθ1 : θ < 1 := hθ_lt₁.trans hθ₁
  have h_fin : ∀ {w : C.SumType} {θ' : ℝ}, C.kInfMethodENorm θ' q w < ∞ →
      C.kTwoMethodENorm θ' q w < ∞ := fun {w} {θ'} hw ↦
    (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ' q w).trans_lt (by finiteness)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · have h0' := C.fstToSum_kInfMethodENorm_top_le hθ₀ hθ₀_lt hθ1 one_pos ha
    have h1' := C.sndToSum_kInfMethodENorm_top_le hθ0 hθ_lt₁ hθ₁ one_pos ha
    simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h0' h1'
    exact ⟨h_fin (h0'.trans_lt (by finiteness)), h_fin (h1'.trans_lt (by finiteness))⟩
  · set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    have h0' := C.fstToSum_kInfMethodENorm_rpow_le hθ₀ hθ₀_lt hθ1 hq hqtop one_pos ha
    have h1' := C.sndToSum_kInfMethodENorm_rpow_le hθ0 hθ_lt₁ hθ₁ hq hqtop one_pos ha
    simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h0' h1'
    have hfin_set : ∀ {S : Set ℝ} (hS : MeasurableSet S) {θ' : ℝ},
        (∀ t : ℝ, 0 < t → t ∈ S → t ^ (-θ') ≤ t ^ (-θ)) →
        ∫⁻ t in S, (ENNReal.ofReal (t ^ (-θ')) * C.kInfFunctional t u) ^ p
          ∂TauCeti.multHaar < ∞ := fun {S} hS {θ'} hle_exp ↦ by
      refine lt_of_le_of_lt ?_ (ENNReal.rpow_lt_top_of_nonneg hp.le hu.ne)
      simp only [kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      refine (setLIntegral_mono_ae' hS ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht htS
      exact ENNReal.rpow_le_rpow
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hle_exp t ht htS)) zero_le)
        hp.le
    have hIic_fin := hfin_set measurableSet_Iic fun t ht ht1 ↦
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_le_neg hθ₀_lt.le)
    have hIoi_fin := hfin_set measurableSet_Ioi fun t _ ht1 ↦
      Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (neg_le_neg hθ_lt₁.le)
    have h_of_pow : ∀ {w : C.SumType} {θ' : ℝ}, C.kInfMethodENorm θ' q w ^ p < ∞ →
        C.kTwoMethodENorm θ' q w < ∞ := fun {w} {θ'} hpow ↦ h_fin <| by
      by_contra! htop; rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hp] at hpow
      exact lt_irrefl ∞ hpow
    exact ⟨h_of_pow (h0'.trans_lt (by finiteness)), h_of_pow (h1'.trans_lt (by finiteness))⟩

end CoupleHelpers

private lemma reiterate_lift_step {A₀ A₁ V : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    (C : GroupCouple A₀ A₁ V) {θ' α s m M' b_norm : ℝ} (hM' : 0 < M') (hm : m ≤ M')
    {q : ℝ≥0∞} {w : C.SumType} {s_pow : ℝ} (hs_eq : s_pow = s ^ α)
    (hb : ENNReal.ofReal b_norm ≤ ENNReal.ofReal m * C.kTwoMethodENorm θ' q w) :
    ENNReal.ofReal s_pow * ENNReal.ofReal b_norm ≤
      ENNReal.ofReal (M' * Real.sqrt 2) * (ENNReal.ofReal (s ^ α) * C.kInfMethodENorm θ' q w) := by
  rw [hs_eq]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hm)
    (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ' q _) zero_le zero_le))
    zero_le).trans_eq ?_
  rw [← mul_assoc (ENNReal.ofReal M'), ← ENNReal.ofReal_mul hM'.le]; ring

private lemma reiterate_lift_rpow_step {A₀ A₁ V : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    (C : GroupCouple A₀ A₁ V) {θ' α s p m M' b_norm : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hM' : 0 < M') (hm : m ≤ M')
    {q : ℝ≥0∞} {w : C.SumType} {s_pow : ℝ} (hs_eq : s_pow = s ^ α)
    (hb : ENNReal.ofReal b_norm ≤ ENNReal.ofReal m * C.kTwoMethodENorm θ' q w) :
    (ENNReal.ofReal s_pow * ENNReal.ofReal b_norm) ^ p ≤
      ENNReal.ofReal ((M' * Real.sqrt 2) ^ p) *
        (ENNReal.ofReal (s ^ (α * p)) * C.kInfMethodENorm θ' q w ^ p) := by
  refine (ENNReal.rpow_le_rpow (C.reiterate_lift_step hM' hm hs_eq hb) hp.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _),
    ENNReal.ofReal_rpow_of_pos (mul_pos hM' (Real.sqrt_pos.mpr two_pos)),
    ← Real.rpow_mul hs.le, mul_comm α p]

private lemma ofReal_mul_three_add_eq {m a₀ a₁ a₂ twoP : ℝ}
    (hm : 0 ≤ m) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (htwoP : 0 ≤ twoP) (T A : ℝ≥0∞) :
    ENNReal.ofReal m * (ENNReal.ofReal a₀ * T + ENNReal.ofReal a₁ * (ENNReal.ofReal twoP * A) +
        ENNReal.ofReal a₂ * (ENNReal.ofReal twoP * A)) =
      ENNReal.ofReal (m * a₀) * T + ENNReal.ofReal (m * (a₁ + a₂) * twoP) * A := by
  rw [mul_add, mul_add, ← mul_assoc _ _ T, ← ENNReal.ofReal_mul hm,
    ← mul_assoc (ENNReal.ofReal m), ← mul_assoc (ENNReal.ofReal m), ← ENNReal.ofReal_mul hm,
    ← ENNReal.ofReal_mul hm, ← mul_assoc _ (ENNReal.ofReal twoP),
    ← mul_assoc _ (ENNReal.ofReal twoP), ← ENNReal.ofReal_mul (mul_nonneg hm ha₁),
    ← ENNReal.ofReal_mul (mul_nonneg hm ha₂), add_assoc (ENNReal.ofReal (m * a₀) * T),
    ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; ring_nf

private lemma lintegral_psi_rpow {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∫⁻ s, ENNReal.ofReal (α * if s ≤ 1 then s else s⁻¹) ^ p ∂TauCeti.multHaar =
      ENNReal.ofReal (2 * α ^ p * p⁻¹) := by
  let Dd : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (α * if s ≤ 1 then s else s⁻¹) ^ p
  have hsplit := (lintegral_add_compl (μ := TauCeti.multHaar) Dd
    (measurableSet_Iic (a := (1 : ℝ)))).symm
  rw [compl_Iic] at hsplit
  have hI1 : ∫⁻ s in Iic (1 : ℝ), ENNReal.ofReal (s ^ p) ∂TauCeti.multHaar =
      ENNReal.ofReal p⁻¹ := by
    simpa using lintegral_Iic_rpow_multHaar_ar one_pos hp
  have hI1_neg : ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-p)) ∂TauCeti.multHaar =
      ENNReal.ofReal p⁻¹ := by
    simpa using lintegral_Ioi_rpow_neg_multHaar_ar one_pos hp
  have h1 : ∫⁻ s in Iic (1 : ℝ), Dd s ∂TauCeti.multHaar = ENNReal.ofReal (α ^ p * p⁻¹) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hα.le p), ← hI1, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar,
      ae_restrict_mem measurableSet_Iic] with s hs (hs1 : s ≤ 1)
    dsimp [Dd]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs1)), ENNReal.ofReal_mul hα.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hα,
      ENNReal.ofReal_rpow_of_pos hs]
  have h2 : ∫⁻ s in Ioi (1 : ℝ), Dd s ∂TauCeti.multHaar = ENNReal.ofReal (α ^ p * p⁻¹) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hα.le p), ← hI1_neg,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar,
      ae_restrict_mem measurableSet_Ioi] with s hs (hs1 : 1 < s)
    dsimp [Dd]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le_of_gt hs1) h)),
      ENNReal.ofReal_mul hα.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_pos hα, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hs),
      Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  rw [hsplit, h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

section TwoCouples

private lemma le_mul_iInf_decomp {A₀ A₁ : Type*} {P : A₀ → A₁ → Prop}
    {g : A₀ → A₁ → ℝ≥0∞} {c X : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (h : ∀ a₀ a₁, P a₀ a₁ → X ≤ c * g a₀ a₁) :
    X ≤ c * ⨅ (a₀ : A₀) (a₁ : A₁) (_ : P a₀ a₁), g a₀ a₁ := by
  rw [← ENNReal.div_le_iff' hc0 hctop]
  exact le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hp ↦
    (ENNReal.div_le_iff' hc0 hctop).mpr (h a₀ a₁ hp)

variable {A₀ A₁ V A'₀ A'₁ W : Type*}
  [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
  [AddCommGroup A'₀] [Norm A'₀] [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W]
  {C : GroupCouple A₀ A₁ V} {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType)

private lemma kInfFunctional_reiterate_le {θ₀ θ₁ M₀ M₁ : ℝ} (_hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀,
      C.kTwoMethodENorm θ₀ ∞ (j (D.fstToSum a'₀)) ≤ ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁,
      C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖)
    {t : ℝ} (ht : 0 < t) (v : D.SumType) :
    C.kInfFunctional t (j v) ≤
      ENNReal.ofReal (2 * max C.K₀ C.K₁ * max (max M₀ M₁) 1 * t ^ θ₀) *
        D.kInfFunctional (t ^ (θ₁ - θ₀)) v := by
  set M := max (max M₀ M₁) 1; set K := max C.K₀ C.K₁
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_pos : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  rw [D.kInfFunctional_def]
  refine le_mul_iInf_decomp (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
    fun a'₀ a'₁ hv ↦ ?_
  have hM₀ : ENNReal.ofReal M₀ ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal ((le_max_left M₀ M₁).trans (le_max_left _ 1))
  have hM₁ : ENNReal.ofReal M₁ ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal ((le_max_right M₀ M₁).trans (le_max_left _ 1))
  have h0 : C.kInfFunctional t (j (D.fstToSum a'₀)) ≤
      ENNReal.ofReal (M * t ^ θ₀) * ENNReal.ofReal ‖a'₀‖ := by
    calc C.kInfFunctional t (j (D.fstToSum a'₀))
        ≤ ENNReal.ofReal (t ^ θ₀) * C.kTwoMethodENorm θ₀ ∞ (j (D.fstToSum a'₀)) :=
          C.kInfFunctional_le_kTwoMethodENorm_top θ₀ ht _
      _ ≤ ENNReal.ofReal (t ^ θ₀) * (ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖) :=
          mul_le_mul_of_nonneg_left (hsub₀ a'₀) zero_le
      _ ≤ ENNReal.ofReal (t ^ θ₀) * (ENNReal.ofReal M * ENNReal.ofReal ‖a'₀‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM₀ zero_le) zero_le
      _ = ENNReal.ofReal (M * t ^ θ₀) * ENNReal.ofReal ‖a'₀‖ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_comm (t ^ θ₀) M]
  have h1 : C.kInfFunctional t (j (D.sndToSum a'₁)) ≤
      ENNReal.ofReal (M * t ^ θ₀) * (ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖) := by
    calc C.kInfFunctional t (j (D.sndToSum a'₁))
        ≤ ENNReal.ofReal (t ^ θ₁) * C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) :=
          C.kInfFunctional_le_kTwoMethodENorm_top θ₁ ht _
      _ ≤ ENNReal.ofReal (t ^ θ₁) * (ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖) :=
          mul_le_mul_of_nonneg_left (hsub₁ a'₁) zero_le
      _ ≤ ENNReal.ofReal (t ^ θ₁) * (ENNReal.ofReal M * ENNReal.ofReal ‖a'₁‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM₁ zero_le) zero_le
      _ = ENNReal.ofReal (M * t ^ θ₀) *
            (ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
            ← mul_assoc (ENNReal.ofReal (M * t ^ θ₀)),
            ← ENNReal.ofReal_mul (mul_nonneg hM_pos.le (Real.rpow_nonneg ht.le _))]
          congr 2; rw [mul_assoc M, ← Real.rpow_add ht, add_sub_cancel, mul_comm (t ^ θ₁) M]
  have hsum : C.kInfFunctional t (j v) ≤ ENNReal.ofReal (K * (M * t ^ θ₀)) *
      (ENNReal.ofReal ‖a'₀‖ + ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖) := by
    calc C.kInfFunctional t (j v)
        = C.kInfFunctional t (j (D.fstToSum a'₀) + j (D.sndToSum a'₁)) := by
          rw [← map_add, hv]
      _ ≤ ENNReal.ofReal K *
            (C.kInfFunctional t (j (D.fstToSum a'₀)) + C.kInfFunctional t (j (D.sndToSum a'₁))) :=
          C.kInfFunctional_add_le t _ _
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (M * t ^ θ₀) * ENNReal.ofReal ‖a'₀‖ +
            ENNReal.ofReal (M * t ^ θ₀) *
              (ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 h1) zero_le
      _ = ENNReal.ofReal (K * (M * t ^ θ₀)) *
            (ENNReal.ofReal ‖a'₀‖ + ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖) := by
          rw [← mul_add, ← mul_assoc, ENNReal.ofReal_mul hK_pos.le]
  have hmax_le : ENNReal.ofReal ‖a'₀‖ + ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖ ≤
      2 * max (ENNReal.ofReal ‖a'₀‖) (ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖) := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc C.kInfFunctional t (j v)
      ≤ ENNReal.ofReal (K * (M * t ^ θ₀)) *
          (2 * max (ENNReal.ofReal ‖a'₀‖)
            (ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖)) :=
        hsum.trans (mul_le_mul_of_nonneg_left hmax_le zero_le)
    _ = ENNReal.ofReal (2 * K * M * t ^ θ₀) *
          max (ENNReal.ofReal ‖a'₀‖) (ENNReal.ofReal (t ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖a'₁‖) := by
        rw [← ENNReal.ofReal_ofNat, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

private lemma reiterate_choose_fix {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u)
    {u : C.SumType} (hu : C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u < ∞) :
    ∃ v : D.SumType, j v = u := by
  obtain ⟨a₀, a₁, hfix⟩ := C.exists_eq_fstToSum_add_sndToSum u
  obtain ⟨hf0, hf1⟩ := C.hfin_decomp_reiterate hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hu hfix
  obtain ⟨a'₀, ha'₀, _⟩ := hlift₀ _ hf0; obtain ⟨a'₁, ha'₁, _⟩ := hlift₁ _ hf1
  exact ⟨D.fstToSum a'₀ + D.sndToSum a'₁, by rw [map_add, ha'₀, ha'₁, hfix]⟩

private lemma reiterate_near_opt_lift (hj : Function.Injective j)
    {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u)
    {u : C.SumType} (hu : C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u < ∞)
    {v : D.SumType} (hv : j v = u) {s δ : ℝ} (hδ : 0 < δ) :
    ∃ (a₀ : A₀) (a₁ : A₁) (b'₀ : A'₀) (b'₁ : A'₁),
      C.fstToSum a₀ + C.sndToSum a₁ = u ∧ D.fstToSum b'₀ + D.sndToSum b'₁ = v ∧
      max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal s * ENNReal.ofReal ‖a₁‖) <
        C.kInfFunctional s u + ENNReal.ofReal δ ∧
      ENNReal.ofReal ‖b'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q (C.fstToSum a₀) ∧
      ENNReal.ofReal ‖b'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q (C.sndToSum a₁) := by
  have hlt : C.kInfFunctional s u < C.kInfFunctional s u + ENNReal.ofReal δ :=
    ENNReal.lt_add_right (C.kInfFunctional_lt_top s u).ne (ENNReal.ofReal_pos.mpr hδ).ne'
  rw [C.kInfFunctional_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨a₀, a₁, ha, hmax⟩ := hlt; rw [← C.kInfFunctional_def] at hmax
  obtain ⟨hf0, hf1⟩ := C.hfin_decomp_reiterate hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hu ha
  obtain ⟨b'₀, hb'₀_eq, hb'₀_bd⟩ := hlift₀ _ hf0
  obtain ⟨b'₁, hb'₁_eq, hb'₁_bd⟩ := hlift₁ _ hf1
  exact ⟨a₀, a₁, b'₀, b'₁, ha, hj (by rw [map_add, hb'₀_eq, hb'₁_eq, ha, hv]),
    hmax, hb'₀_bd, hb'₁_bd⟩

private lemma reiterate_converse_top (hj : Function.Injective j)
    {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ ∞ u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ ∞ u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ ∞ u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ ∞ u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : C.SumType,
      C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) ∞ u < ∞ →
        ∃ v : D.SumType, j v = u ∧
          D.kInfMethodENorm η ∞ v ≤
            ENNReal.ofReal c * C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) ∞ u := by
  set θ := (1 - η) * θ₀ + η * θ₁
  have hθ₀_lt : θ₀ < θ := by dsimp [θ]; nlinarith
  have hθ_lt₁ : θ < θ₁ := by dsimp [θ]; nlinarith
  have hθ0 : 0 < θ := hθ₀.trans hθ₀_lt; have hθ1 : θ < 1 := hθ_lt₁.trans hθ₁
  set K := max C.K₀ C.K₁; set M' := max (max m₀ m₁) 1
  have hK_pos : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm₀_le : m₀ ≤ M' := (le_max_left m₀ m₁).trans (le_max_left _ 1)
  have hm₁_le : m₁ ≤ M' := (le_max_right m₀ m₁).trans (le_max_left _ 1)
  set c_top := M' * Real.sqrt 2 * (4 * K); have hc_top : 0 < c_top := by positivity
  refine ⟨c_top, hc_top, fun u hu ↦ ?_⟩
  obtain ⟨v, hv_eq⟩ := reiterate_choose_fix j hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ ENNReal.top_ne_zero hlift₀
    hlift₁ hu
  refine ⟨v, hv_eq, ?_⟩
  conv_lhs => rw [D.kInfMethodENorm_def]; simp only [↓reduceIte]
  refine iSup₂_le fun r (hr : 0 < r) ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set s := r ^ (θ₁ - θ₀)⁻¹; have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsr : s ^ (θ₁ - θ₀) = r := by
    dsimp [s]; rw [← Real.rpow_mul hr.le, inv_mul_cancel₀ (sub_pos.mpr hθ₀₁).ne', Real.rpow_one]
  set ε' := (ε : ℝ) / c_top; have hε' : 0 < ε' := div_pos (NNReal.coe_pos.mpr hε) hc_top
  obtain ⟨a₀, a₁, b'₀, b'₁, ha, hbv, hmax, hb'₀_bd, hb'₁_bd⟩ := reiterate_near_opt_lift j hj hθ₀
    hθ₀₁ hθ₁ hη₀ hη₁ ENNReal.top_ne_zero hlift₀ hlift₁ hu hv_eq
    (mul_pos hε' (Real.rpow_pos_of_pos hs θ))
  have hs_c : ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (ε' * s ^ θ) = ENNReal.ofReal ε' := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), mul_comm ε' _, ← mul_assoc,
      ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
  have hK_sup : ENNReal.ofReal (s ^ (-θ)) * C.kInfFunctional s u ≤ C.kInfMethodENorm θ ∞ u := by
    rw [C.kInfMethodENorm_def]; simp only [↓reduceIte]; exact le_iSup₂_of_le s hs le_rfl
  have hmax_bd : max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
        (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ≤
      C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε' :=
    max_le ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hmax.le) zero_le).trans
        (by rw [mul_add, hs_c]; gcongr))
      (by rw [ENNReal.ofReal_mul hs.le]; exact (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans hmax.le) zero_le).trans (by rw [mul_add, hs_c]; gcongr))
  have hb0_bd : ENNReal.ofReal (r ^ (-η)) * ENNReal.ofReal ‖b'₀‖ ≤
      ENNReal.ofReal (M' * Real.sqrt 2 * (2 * K)) *
        (C.kInfMethodENorm θ ∞ u + (C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε')) := by
    refine ((C.reiterate_lift_step hM'_pos hm₀_le (α := -(θ - θ₀)) (s_pow := r ^ (-η))
      (by rw [← hsr, ← Real.rpow_mul hs.le]; congr 1; dsimp [θ]; ring) hb'₀_bd).trans
      (mul_le_mul_of_nonneg_left (C.fstToSum_kInfMethodENorm_top_le hθ₀ hθ₀_lt hθ1 hs ha)
        zero_le)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; gcongr
  have hb1_bd : ENNReal.ofReal (r ^ (-η)) * (ENNReal.ofReal r * ENNReal.ofReal ‖b'₁‖) ≤
      ENNReal.ofReal (M' * Real.sqrt 2 * (2 * K)) *
        (C.kInfMethodENorm θ ∞ u + (C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε')) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    refine ((C.reiterate_lift_step hM'_pos hm₁_le (by
      rw [← hsr, ← Real.rpow_one (s ^ (θ₁ - θ₀)), ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le,
        ← Real.rpow_add hs]; congr 1; dsimp [θ]; ring) hb'₁_bd).trans
      (mul_le_mul_of_nonneg_left (C.sndToSum_kInfMethodENorm_top_le hθ0 hθ_lt₁ hθ₁ hs ha)
        zero_le)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; gcongr
  have hK_le : ENNReal.ofReal (r ^ (-η)) * D.kInfFunctional r v ≤
      ENNReal.ofReal (r ^ (-η)) *
        max (ENNReal.ofReal ‖b'₀‖) (ENNReal.ofReal r * ENNReal.ofReal ‖b'₁‖) := by
    gcongr; exact D.kInfFunctional_le_of_decomp (t := r) hbv
  refine ((le_total (ENNReal.ofReal ‖b'₀‖) (ENNReal.ofReal r * ENNReal.ofReal ‖b'₁‖)).elim
    (fun h ↦ (hK_le.trans_eq (by rw [max_eq_right h])).trans hb1_bd)
    (fun h ↦ (hK_le.trans_eq (by rw [max_eq_left h])).trans hb0_bd)).trans ?_
  have hM2K : ENNReal.ofReal c_top = 2 * ENNReal.ofReal (M' * Real.sqrt 2 * (2 * K)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; dsimp [c_top]; ring
  rw [← add_assoc, ← two_mul (C.kInfMethodENorm θ ∞ u), mul_add, ← mul_assoc _ 2, mul_comm _ 2,
    mul_assoc 2, ← mul_assoc 2, ← hM2K,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ M' * Real.sqrt 2 * (2 * K))]
  gcongr; rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
  rw [show M' * Real.sqrt 2 * (2 * K) * ε' = (ε : ℝ) / 2 by
    dsimp [ε', c_top]; field_simp [hc_top.ne']; ring]
  linarith [NNReal.coe_nonneg ε]

private lemma reiterate_converse_finite (hj : Function.Injective j)
    {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0) (hqtop : q ≠ ∞) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : C.SumType,
      C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u < ∞ →
        ∃ v : D.SumType, j v = u ∧
          D.kInfMethodENorm η q v ≤
            ENNReal.ofReal c * C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u := by
  set θ := (1 - η) * θ₀ + η * θ₁
  have hθ₀_lt : θ₀ < θ := by dsimp [θ]; nlinarith
  have hθ_lt₁ : θ < θ₁ := by dsimp [θ]; nlinarith
  have hθ0 : 0 < θ := hθ₀.trans hθ₀_lt; have hθ1 : θ < 1 := hθ_lt₁.trans hθ₁
  set K := max C.K₀ C.K₁; set M' := max (max m₀ m₁) 1; set p := q.toReal
  have hp : 0 < p := ENNReal.toReal_pos hq hqtop
  have hK_pos : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm₀_le : m₀ ≤ M' := (le_max_left m₀ m₁).trans (le_max_left _ 1)
  have hm₁_le : m₁ ≤ M' := (le_max_right m₀ m₁).trans (le_max_left _ 1)
  have h1θ₀ : 0 < 1 - θ₀ := by linarith
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁
  have hθ₁_pos : 0 < θ₁ := hθ₀.trans hθ₀₁
  set c_T := (M' * Real.sqrt 2) ^ p * (2 * K) ^ p
  set c_N0 := (M' * Real.sqrt 2) ^ p * ((2 * K) ^ p * (p * (1 - θ₀))⁻¹ + (p * θ₀)⁻¹) * 2 ^ p
  set c_N1 := (M' * Real.sqrt 2) ^ p * ((p * (1 - θ₁))⁻¹ + (2 * K) ^ p * (p * θ₁)⁻¹) * 2 ^ p
  set c_N := c_N0 + c_N1
  have hc_T : 0 < c_T := by positivity
  have hc_N0 : 0 < c_N0 := by positivity
  have hc_N1 : 0 < c_N1 := by positivity
  have hc_N : 0 < c_N := add_pos hc_N0 hc_N1
  set c_tot := (θ₁ - θ₀) * (c_N + c_T * ((θ - θ₀) * p)⁻¹ + c_T * ((θ₁ - θ) * p)⁻¹)
  have hc_tot : 0 < c_tot := by
    have := sub_pos.mpr hθ₀₁; have := sub_pos.mpr hθ₀_lt; have := sub_pos.mpr hθ_lt₁; positivity
  refine ⟨c_tot ^ p⁻¹, Real.rpow_pos_of_pos hc_tot _, fun u hu ↦ ?_⟩
  obtain ⟨v, hv_eq⟩ := reiterate_choose_fix j hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hlift₀ hlift₁ hu
  refine ⟨v, hv_eq, ?_⟩
  have hpow_tot : ENNReal.ofReal (θ₁ - θ₀)⁻¹ * D.kInfMethodENorm η q v ^ p ≤
      ENNReal.ofReal ((θ₁ - θ₀)⁻¹ * c_tot) * C.kInfMethodENorm θ q u ^ p := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set α := ((ε : ℝ) * p / (2 * c_N)) ^ p⁻¹
    have hα : 0 < α := Real.rpow_pos_of_pos
      (div_pos (mul_pos (NNReal.coe_pos.mpr hε) hp) (mul_pos two_pos hc_N)) _
    let ψ : ℝ → ℝ := fun s ↦ if s ≤ 1 then s else s⁻¹
    let B : ℝ → ℝ≥0∞ := fun s ↦ (ENNReal.ofReal (s ^ (-θ)) * C.kInfFunctional s u) ^ p
    let Dd : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (α * ψ s) ^ p
    let g₀ : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (t ^ (-θ₀)) * C.kInfFunctional t u) ^ p
    let g₁ : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ p
    let T₁ : ℝ → ℝ≥0∞ :=
      fun s ↦ ENNReal.ofReal (s ^ (-((θ - θ₀) * p))) * ∫⁻ t in Iic s, g₀ t ∂TauCeti.multHaar
    let T₂ : ℝ → ℝ≥0∞ :=
      fun s ↦ ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) * ∫⁻ t in Ioi s, g₁ t ∂TauCeti.multHaar
    have hg₀ : Measurable g₀ := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-θ₀))).mul (C.measurable_kInfFunctional u)).pow_const p
    have hg₁ : Measurable g₁ := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-θ₁))).mul (C.measurable_kInfFunctional u)).pow_const p
    have hB_meas : Measurable B := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-θ))).mul (C.measurable_kInfFunctional u)).pow_const p
    have hDd_meas : Measurable Dd := (ENNReal.measurable_ofReal.comp
      ((Measurable.ite measurableSet_Iic measurable_id measurable_inv).const_mul α)).pow_const p
    have hT₁_meas : Measurable T₁ := (ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const _)).mul (measurable_setLIntegral_Iic_multHaar hg₀)
    have hT₂_meas : Measurable T₂ := (ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const _)).mul (measurable_setLIntegral_Ioi_multHaar hg₁)
    have hpt : ∀ s : ℝ, 0 < s →
        (ENNReal.ofReal ((s ^ (θ₁ - θ₀)) ^ (-η)) * D.kInfFunctional (s ^ (θ₁ - θ₀)) v) ^ p ≤
          ENNReal.ofReal c_N * B s + ENNReal.ofReal c_N * Dd s +
            ENNReal.ofReal c_T * T₁ s + ENNReal.ofReal c_T * T₂ s := by
      intro s hs
      have hψ_pos : 0 < ψ s := by dsimp [ψ]; split_ifs <;> positivity
      obtain ⟨a₀, a₁, b'₀, b'₁, ha, hbv, hmax, hb'₀_bd, hb'₁_bd⟩ := reiterate_near_opt_lift j hj
        hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hlift₀ hlift₁ hu hv_eq
        (mul_pos (mul_pos hα (Real.rpow_pos_of_pos hs θ)) hψ_pos)
      have hBD_c : ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (α * s ^ θ * ψ s) =
          ENNReal.ofReal (α * ψ s) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
        congr 1
        calc s ^ (-θ) * (α * s ^ θ * ψ s) = α * ((s ^ (-θ) * s ^ θ) * ψ s) := by ring
          _ = α * ψ s := by rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
      have hN₀_le : (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ p ≤
          ENNReal.ofReal (2 ^ p) * (B s + Dd s) :=
        (ENNReal.rpow_le_rpow ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hmax.le)
          zero_le).trans_eq (by rw [mul_add, hBD_c])) hp.le).trans (add_rpow_le_mul hp.le)
      have hN₁_le : (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ p ≤
          ENNReal.ofReal (2 ^ p) * (B s + Dd s) := by
        refine (ENNReal.rpow_le_rpow ?_ hp.le).trans (add_rpow_le_mul hp.le)
        rw [ENNReal.ofReal_mul hs.le, ← hBD_c, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hmax.le) zero_le
      have hb0_pow : (ENNReal.ofReal ((s ^ (θ₁ - θ₀)) ^ (-η)) * ENNReal.ofReal ‖b'₀‖) ^ p ≤
          ENNReal.ofReal c_T * T₁ s + ENNReal.ofReal c_N0 * (B s + Dd s) := by
        have hstep := C.reiterate_lift_rpow_step hs hp hM'_pos hm₀_le (α := -(θ - θ₀))
          (s_pow := (s ^ (θ₁ - θ₀)) ^ (-η))
          (by rw [← Real.rpow_mul hs.le]; congr 1; dsimp [θ]; ring) hb'₀_bd
        rw [show -(θ - θ₀) * p = -((θ - θ₀) * p) by ring] at hstep
        have hrhs := (C.fstToSum_kInfMethodENorm_rpow_le hθ₀ hθ₀_lt hθ1 hq hqtop hs ha).trans
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN₁_le zero_le))
            (mul_le_mul_of_nonneg_left hN₀_le zero_le))
        exact (hstep.trans (mul_le_mul_of_nonneg_left hrhs zero_le)).trans_eq
          (ofReal_mul_three_add_eq (by positivity) (by positivity) (by positivity) (by positivity)
            _ _)
      have hb1_pow : (ENNReal.ofReal ((s ^ (θ₁ - θ₀)) ^ (-η)) *
            (ENNReal.ofReal (s ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖b'₁‖)) ^ p ≤
          ENNReal.ofReal c_T * T₂ s + ENNReal.ofReal c_N1 * (B s + Dd s) := by
        have hstep := C.reiterate_lift_rpow_step hs hp hM'_pos hm₁_le (α := θ₁ - θ)
          (s_pow := (s ^ (θ₁ - θ₀)) ^ (-η) * s ^ (θ₁ - θ₀))
          (by rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]; congr 1; dsimp [θ]; ring) hb'₁_bd
        rw [← mul_assoc (ENNReal.ofReal ((s ^ (θ₁ - θ₀)) ^ (-η))),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hs.le _) _)]
        have hrhs := (C.sndToSum_kInfMethodENorm_rpow_le hθ0 hθ_lt₁ hθ₁ hq hqtop hs ha).trans
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN₁_le zero_le))
            (mul_le_mul_of_nonneg_left hN₀_le zero_le))
        exact (hstep.trans (mul_le_mul_of_nonneg_left hrhs zero_le)).trans_eq
          (ofReal_mul_three_add_eq (by positivity) (by positivity) (by positivity) (by positivity)
            _ _)
      have hsum_eq : (ENNReal.ofReal c_T * T₁ s + ENNReal.ofReal c_N0 * (B s + Dd s)) +
            (ENNReal.ofReal c_T * T₂ s + ENNReal.ofReal c_N1 * (B s + Dd s)) =
          ENNReal.ofReal c_N * B s + ENNReal.ofReal c_N * Dd s +
            ENNReal.ofReal c_T * T₁ s + ENNReal.ofReal c_T * T₂ s := by
        rw [show ENNReal.ofReal c_N = ENNReal.ofReal c_N0 + ENNReal.ofReal c_N1 from
          ENNReal.ofReal_add hc_N0.le hc_N1.le]; ring
      have hK_bd : ENNReal.ofReal ((s ^ (θ₁ - θ₀)) ^ (-η)) *
            D.kInfFunctional (s ^ (θ₁ - θ₀)) v ≤
          ENNReal.ofReal ((s ^ (θ₁ - θ₀)) ^ (-η)) *
            max (ENNReal.ofReal ‖b'₀‖)
              (ENNReal.ofReal (s ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖b'₁‖) := by
        gcongr; exact D.kInfFunctional_le_of_decomp (t := s ^ (θ₁ - θ₀)) hbv
      exact (le_total (ENNReal.ofReal ‖b'₀‖)
          (ENNReal.ofReal (s ^ (θ₁ - θ₀)) * ENNReal.ofReal ‖b'₁‖)).elim
        (fun h ↦ ((ENNReal.rpow_le_rpow (hK_bd.trans_eq (by rw [max_eq_right h])) hp.le).trans
          hb1_pow).trans (le_add_self.trans_eq hsum_eq))
        (fun h ↦ ((ENNReal.rpow_le_rpow (hK_bd.trans_eq (by rw [max_eq_left h])) hp.le).trans
          hb0_pow).trans (le_self_add.trans_eq hsum_eq))
    let f : ℝ → ℝ≥0∞ := fun r ↦ (ENNReal.ofReal (r ^ (-η)) * D.kInfFunctional r v) ^ p
    have hf : Measurable f := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-η))).mul (D.measurable_kInfFunctional v)).pow_const p
    have hB_int : ∫⁻ s, B s ∂TauCeti.multHaar = C.kInfMethodENorm θ q u ^ p := by
      simp only [B, kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    have hDd_int : ENNReal.ofReal c_N * ∫⁻ s, Dd s ∂TauCeti.multHaar = ε := by
      rw [show ∫⁻ s, Dd s ∂TauCeti.multHaar = ENNReal.ofReal (2 * α ^ p * p⁻¹) from
        lintegral_psi_rpow hα hp, ← ENNReal.ofReal_mul hc_N.le, ← ENNReal.ofReal_coe_nnreal]
      congr 1; rw [show α ^ p = (ε : ℝ) * p / (2 * c_N) by
        dsimp [α]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one]]
      field_simp [hp.ne', hc_N.ne']
    have hT₁_int : ∫⁻ s, T₁ s ∂TauCeti.multHaar =
        ENNReal.ofReal ((θ - θ₀) * p)⁻¹ * C.kInfMethodENorm θ q u ^ p := by
      rw [tonelli_Iic_multHaar (mul_pos (sub_pos.mpr hθ₀_lt) hp) hg₀, ← hB_int]; congr 1
      refine lintegral_congr_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      dsimp [g₀, B]; rw [ofReal_rpow_mul_rpow ht hp, ofReal_rpow_mul_rpow ht hp, ← mul_assoc,
        ofReal_rpow_mul_eq ht, show -((θ - θ₀) * p) + p * -θ₀ = p * -θ by ring]
    have hT₂_int : ∫⁻ s, T₂ s ∂TauCeti.multHaar =
        ENNReal.ofReal ((θ₁ - θ) * p)⁻¹ * C.kInfMethodENorm θ q u ^ p := by
      rw [tonelli_Ioi_multHaar (mul_pos (sub_pos.mpr hθ_lt₁) hp) hg₁, ← hB_int]; congr 1
      refine lintegral_congr_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      dsimp [g₁, B]; rw [ofReal_rpow_mul_rpow ht hp, ofReal_rpow_mul_rpow ht hp, ← mul_assoc,
        ofReal_rpow_mul_eq ht, show (θ₁ - θ) * p + p * -θ₁ = p * -θ by ring]
    have hmono_int := lintegral_mono_ae
      (by filter_upwards [TauCeti.ae_pos_multHaar] with s hs; exact hpt s hs)
    rw [lintegral_comp_rpow_multHaar (sub_pos.mpr hθ₀₁).ne' hf, abs_of_pos (sub_pos.mpr hθ₀₁),
      show ∫⁻ r, f r ∂TauCeti.multHaar = D.kInfMethodENorm η q v ^ p by
        simp only [f, kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one],
      lintegral_add_left (f := fun s ↦ ENNReal.ofReal c_N * B s + ENNReal.ofReal c_N * Dd s +
          ENNReal.ofReal c_T * T₁ s) (((hB_meas.const_mul _).add (hDd_meas.const_mul _)).add
          (hT₁_meas.const_mul _)) (fun s ↦ ENNReal.ofReal c_T * T₂ s),
      lintegral_add_left (f := fun s ↦ ENNReal.ofReal c_N * B s + ENNReal.ofReal c_N * Dd s)
        ((hB_meas.const_mul _).add (hDd_meas.const_mul _)) (fun s ↦ ENNReal.ofReal c_T * T₁ s),
      lintegral_add_left (f := fun s ↦ ENNReal.ofReal c_N * B s) (hB_meas.const_mul _)
        (fun s ↦ ENNReal.ofReal c_N * Dd s),
      lintegral_const_mul _ hB_meas, lintegral_const_mul _ hDd_meas,
      lintegral_const_mul _ hT₁_meas, lintegral_const_mul _ hT₂_meas,
      hB_int, hDd_int, hT₁_int, hT₂_int] at hmono_int
    refine hmono_int.trans_eq ?_
    rw [← mul_assoc (ENNReal.ofReal c_T), ← mul_assoc (ENNReal.ofReal c_T),
      ← ENNReal.ofReal_mul hc_T.le, ← ENNReal.ofReal_mul hc_T.le]
    calc _ = (ENNReal.ofReal c_N + ENNReal.ofReal (c_T * ((θ - θ₀) * p)⁻¹) +
            ENNReal.ofReal (c_T * ((θ₁ - θ) * p)⁻¹)) * C.kInfMethodENorm θ q u ^ p + ε := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_add hc_N.le (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; dsimp [c_tot]; field_simp [(sub_pos.mpr hθ₀₁).ne']
  have hmul := mul_le_mul_of_nonneg_left hpow_tot zero_le (a := ENNReal.ofReal (θ₁ - θ₀))
  have hc_eq : ENNReal.ofReal (c_tot ^ p⁻¹) ^ p = ENNReal.ofReal c_tot := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc_tot p⁻¹),
      ← Real.rpow_mul hc_tot.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sub_pos.mpr hθ₀₁).le,
    ← ENNReal.ofReal_mul (sub_pos.mpr hθ₀₁).le, mul_inv_cancel₀ (sub_pos.mpr hθ₀₁).ne',
    ENNReal.ofReal_one, one_mul, mul_inv_cancel_left₀ (sub_pos.mpr hθ₀₁).ne', ← hc_eq] at hmul
  simpa only [one_div, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] using
    rpow_inv_lintegral_le_mul hp hmul

end TwoCouples

/-- **Lions–Peetre group reiteration (direct embedding)**: under the upper-embedding hypothesis
`A'ᵢ ↪ (A₀, A₁)_{θᵢ, ∞}`, there exists `c > 0` such that
`C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q (j v) ≤ ENNReal.ofReal c * D.kInfMethodENorm η q v`
for all `v : D.SumType`. -/
theorem kInfMethodENorm_reiterate_le {A₀ A₁ V A'₀ A'₁ W : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    [AddCommGroup A'₀] [Norm A'₀] [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W]
    {C : GroupCouple A₀ A₁ V} {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType)
    {θ₀ θ₁ η : ℝ} (_hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (_hθ₁ : θ₁ < 1)
    (_hη₀ : 0 < η) (_hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀,
      C.kTwoMethodENorm θ₀ ∞ (j (D.fstToSum a'₀)) ≤ ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁,
      C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : D.SumType,
      C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q (j v) ≤
        ENNReal.ofReal c * D.kInfMethodENorm η q v := by
  set θ := (1 - η) * θ₀ + η * θ₁
  set C₁ := 2 * max C.K₀ C.K₁ * max (max M₀ M₁) 1
  have hC₁ : 0 < C₁ := by
    have := C.K₀_pos.trans_le (le_max_left C.K₀ C.K₁)
    have := lt_of_lt_of_le zero_lt_one (le_max_right (max M₀ M₁) 1); positivity
  have hlam : 0 < θ₁ - θ₀ := sub_pos.mpr hθ₀₁
  have hpt : ∀ {t : ℝ}, 0 < t → ∀ v : D.SumType,
      ENNReal.ofReal (t ^ (-θ)) * C.kInfFunctional t (j v) ≤
        ENNReal.ofReal C₁ *
          (ENNReal.ofReal ((t ^ (θ₁ - θ₀)) ^ (-η)) * D.kInfFunctional (t ^ (θ₁ - θ₀)) v) := by
    intro t ht v
    refine (mul_le_mul_of_nonneg_left (kInfFunctional_reiterate_le j hM₀ hM₁ hsub₀ hsub₁ ht v)
      zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      show t ^ (-θ) * (C₁ * t ^ θ₀) = C₁ * (t ^ (θ₁ - θ₀)) ^ (-η) by
        rw [← Real.rpow_mul ht.le, mul_comm (t ^ (-θ)) _, mul_assoc, ← Real.rpow_add ht]
        congr 2; dsimp [θ]; ring,
      ENNReal.ofReal_mul hC₁.le, mul_assoc]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · refine ⟨C₁, hC₁, fun v ↦ ?_⟩
    simp only [kInfMethodENorm_def, ENNReal.top_ne_zero, ↓reduceIte]
    refine iSup₂_le fun t (ht : 0 < t) ↦ (hpt ht v).trans ?_
    gcongr; exact le_iSup₂_of_le (t ^ (θ₁ - θ₀)) (Real.rpow_pos_of_pos ht _) le_rfl
  · set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    refine ⟨C₁ * (θ₁ - θ₀) ^ (-p⁻¹), mul_pos hC₁ (Real.rpow_pos_of_pos hlam _), fun v ↦ ?_⟩
    simp only [kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
    let f : ℝ → ℝ≥0∞ := fun r ↦ (ENNReal.ofReal (r ^ (-η)) * D.kInfFunctional r v) ^ p
    have hf : Measurable f := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-η))).mul (D.measurable_kInfFunctional v)).pow_const p
    refine rpow_inv_lintegral_le_mul hp ?_
    have hlint : ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kInfFunctional t (j v)) ^ p
          ∂TauCeti.multHaar ≤
        ∫⁻ t, ENNReal.ofReal (C₁ ^ p) * f (t ^ (θ₁ - θ₀)) ∂TauCeti.multHaar := by
      refine lintegral_mono_ae ?_
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      calc (ENNReal.ofReal (t ^ (-θ)) * C.kInfFunctional t (j v)) ^ p
          ≤ (ENNReal.ofReal C₁ * (ENNReal.ofReal ((t ^ (θ₁ - θ₀)) ^ (-η)) *
              D.kInfFunctional (t ^ (θ₁ - θ₀)) v)) ^ p :=
            ENNReal.rpow_le_rpow (hpt ht v) hp.le
        _ = ENNReal.ofReal (C₁ ^ p) * f (t ^ (θ₁ - θ₀)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hC₁]
    refine hlint.trans_eq ?_
    rw [lintegral_const_mul (ENNReal.ofReal (C₁ ^ p)) (f := fun t ↦ f (t ^ (θ₁ - θ₀)))
        (hf.comp (measurable_id'.pow_const _)),
      lintegral_comp_rpow_multHaar hlam.ne' hf, abs_of_pos hlam, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 2; rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
      neg_mul, inv_mul_cancel₀ hp.ne', Real.rpow_neg hlam.le, Real.rpow_one]

/-- **Lions–Peetre group reiteration (converse lifting)**: if `j : D.SumType →+ C.SumType` is
injective and every finite-norm element in `(A₀, A₁)_{θᵢ, q}` lifts to `A'ᵢ`, then there exists
`c > 0` such that every `u : C.SumType` with `C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u < ∞`
lifts to `v : D.SumType` with `j v = u` and
`D.kInfMethodENorm η q v ≤ ENNReal.ofReal c * C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u`. -/
theorem exists_mem_sumType_kInfMethodENorm_le_reiterate {A₀ A₁ V A'₀ A'₁ W : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    [AddCommGroup A'₀] [Norm A'₀] [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W]
    {C : GroupCouple A₀ A₁ V} {D : GroupCouple A'₀ A'₁ W}
    (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    {m₀ m₁ : ℝ} (_hm₀ : 0 ≤ m₀) (_hm₁ : 0 ≤ m₁)
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : C.SumType,
      C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u < ∞ →
        ∃ v : D.SumType, j v = u ∧
          D.kInfMethodENorm η q v ≤
            ENNReal.ofReal c * C.kInfMethodENorm ((1 - η) * θ₀ + η * θ₁) q u := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · exact reiterate_converse_top j hj hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hlift₀ hlift₁
  · exact reiterate_converse_finite j hj hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hqtop hlift₀ hlift₁

/-- **Subgroup equality for approximation scales under group reiteration**: under both embeddings
`(a)` and `(b)`, the mapped approximation subgroup of `(A'₀, A'₁)` equals that of `(A₀, A₁)`. -/
theorem approxScaleSubgroup_reiterate {A₀ A₁ V A'₀ A'₁ W : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    [AddCommGroup A'₀] [Norm A'₀] [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W]
    {C : GroupCouple A₀ A₁ V} {D : GroupCouple A'₀ A'₁ W}
    (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀,
      C.kTwoMethodENorm θ₀ ∞ (j (D.fstToSum a'₀)) ≤ ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁,
      C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖)
    {m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u) :
    (D.approxScaleSubgroup ((1 - η) / η)
        (if q = ∞ then ∞ else ENNReal.ofReal (η * q.toReal))).map j =
      C.approxScaleSubgroup ((1 - ((1 - η) * θ₀ + η * θ₁)) / ((1 - η) * θ₀ + η * θ₁))
        (if q = ∞ then ∞ else ENNReal.ofReal (((1 - η) * θ₀ + η * θ₁) * q.toReal)) := by
  set θ := (1 - η) * θ₀ + η * θ₁
  have hθ0 : 0 < θ := by dsimp [θ]; nlinarith
  have hθ1 : θ < 1 := by dsimp [θ]; nlinarith
  rw [D.approxScaleSubgroup_eq_kTwoSubgroup hη₀ hη₁ hq,
    C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq]
  obtain ⟨c₁, _, hc₁⟩ := kInfMethodENorm_reiterate_le j hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hM₀ hM₁
    hsub₀ hsub₁
  obtain ⟨c₂, _, hc₂⟩ := exists_mem_sumType_kInfMethodENorm_le_reiterate j hj hθ₀ hθ₀₁ hθ₁
    hη₀ hη₁ hq hm₀ hm₁ hlift₀ hlift₁
  ext u; simp only [AddSubgroup.mem_map, mem_kTwoSubgroup_iff]; constructor
  · rintro ⟨v, hv, rfl⟩
    exact (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ q (j v)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top <| (hc₁ v).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((D.kInfMethodENorm_le_kTwoMethodENorm η q v).trans_lt hv)))
  · intro hu
    have huI : C.kInfMethodENorm θ q u < ∞ :=
      (C.kInfMethodENorm_le_kTwoMethodENorm θ q u).trans_lt hu
    obtain ⟨v, hv_eq, hv_bd⟩ := hc₂ u huI
    exact ⟨v, (D.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm η q v).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hv_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top huI))), hv_eq⟩

/-- **Subgroup equality for `K_2` real interpolation under group reiteration**. -/
theorem kTwoSubgroup_reiterate {A₀ A₁ V A'₀ A'₁ W : Type*}
    [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V]
    [AddCommGroup A'₀] [Norm A'₀] [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W]
    {C : GroupCouple A₀ A₁ V} {D : GroupCouple A'₀ A'₁ W}
    (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀,
      C.kTwoMethodENorm θ₀ ∞ (j (D.fstToSum a'₀)) ≤ ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁,
      C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖)
    {m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u) :
    (D.kTwoSubgroup η q).map j = C.kTwoSubgroup ((1 - η) * θ₀ + η * θ₁) q := by
  have hθ0 : 0 < (1 - η) * θ₀ + η * θ₁ := by nlinarith
  have hθ1 : (1 - η) * θ₀ + η * θ₁ < 1 := by nlinarith
  rw [← D.approxScaleSubgroup_eq_kTwoSubgroup hη₀ hη₁ hq,
    ← C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq]
  exact approxScaleSubgroup_reiterate j hj hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hM₀ hM₁ hsub₀ hsub₁
    hm₀ hm₁ hlift₀ hlift₁

/-! ### 3. Non-degenerate witness on `(ℝ, ℝ)` -/

/-- Non-degenerate witness on any diagonal group couple `(ℝ, ℝ)`: `1` lies in
`ApproxScaleSpace 1 2` with `0 < ‖x‖` and `12 * ‖x‖ ^ 2 = 1`. -/
theorem approxScaleSpace_diag_real_witness (C : GroupCouple ℝ ℝ ℝ)
    (h₀ : ∀ x : ℝ, C.embed₀ x = x) (h₁ : ∀ x : ℝ, C.embed₁ x = x) :
    ∃ x : C.ApproxScaleSpace 1 2,
      x.toSum = C.fstToSum (1 : ℝ) ∧ 0 < ‖x‖ ∧ 12 * ‖x‖ ^ 2 = 1 := by
  have hE : ∀ {t : ℝ}, 0 ≤ t →
      C.eFunctional t (C.fstToSum (1 : ℝ)) = ENNReal.ofReal (max (1 - t) 0) := fun {t} ht ↦ by
    refine le_antisymm ?_ ?_
    · have hsum : C.fstToSum (min t 1) + C.sndToSum (1 - min t 1) = C.fstToSum (1 : ℝ) := by
        ext; simp only [AddSubgroup.coe_add, C.coe_fstToSum, C.coe_sndToSum, h₀, h₁]; ring
      have h1_eq : ‖1 - min t 1‖ = max (1 - t) 0 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_right t 1))]
        exact (le_total t 1).elim
          (fun h ↦ by rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)])
          (fun h ↦ by rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)])
      simpa only [h1_eq] using C.eFunctional_le_of_decomp hsum
        (by rw [Real.norm_of_nonneg (le_min ht zero_le_one)]; exact min_le_left t 1)
    · rw [C.eFunctional_def]
      refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦ le_iInf fun ha₀ ↦ ?_
      have hv := congrArg (fun z : C.SumType ↦ (z : ℝ)) hu
      simp only [AddSubgroup.coe_add, C.coe_fstToSum, C.coe_sndToSum, h₀, h₁] at hv
      have ha0_le : a₀ ≤ t := (le_abs_self a₀).trans (by simpa [Real.norm_eq_abs] using ha₀)
      have ha1_eq : 1 - a₀ = a₁ := (eq_sub_of_add_eq' hv).symm
      have h1t : 1 - t ≤ ‖a₁‖ := by
        rw [← ha1_eq, Real.norm_eq_abs]
        exact (by linarith : 1 - t ≤ 1 - a₀).trans (le_abs_self _)
      exact ENNReal.ofReal_le_ofReal (max_le h1t (norm_nonneg a₁))
  let I := ∫⁻ t in Iio (1 : ℝ), ENNReal.ofReal ((t * (1 - t)) ^ 2) ∂TauCeti.multHaar
  have hcongr : ∫⁻ t, (ENNReal.ofReal (t ^ (1 : ℝ)) * C.eFunctional t (C.fstToSum 1)) ^ (2 : ℝ)
        ∂TauCeti.multHaar = I := by
    dsimp only [I]; rw [← lintegral_indicator measurableSet_Iio]; refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [hE ht.le, Real.rpow_one]
    by_cases ht1 : t < 1
    · rw [indicator_of_mem ht1, max_eq_left (sub_nonneg.mpr ht1.le),
        ← ENNReal.ofReal_mul ht.le, ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg ht.le (sub_nonneg.mpr ht1.le)) zero_le_two, Real.rpow_two]
    · rw [indicator_of_notMem ht1, max_eq_right (sub_nonpos.mpr (not_lt.mp ht1)),
        ENNReal.ofReal_zero, mul_zero, ENNReal.zero_rpow_of_pos two_pos]
  have hadd_eq : I + ENNReal.ofReal (2 / 3 : ℝ) = ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [show ENNReal.ofReal (2 / 3 : ℝ) =
        ∫⁻ t in Iio (1 : ℝ), ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (3 : ℝ)) ∂TauCeti.multHaar by
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_Iio_rpow_multHaar_ar one_pos (by norm_num : (0 : ℝ) < 3), Real.one_rpow,
          one_mul, ← ENNReal.ofReal_mul (by norm_num)]; norm_num,
      show ENNReal.ofReal (3 / 4 : ℝ) =
        (∫⁻ t in Iio (1 : ℝ), ENNReal.ofReal (t ^ (2 : ℝ)) ∂TauCeti.multHaar) +
          ∫⁻ t in Iio (1 : ℝ), ENNReal.ofReal (t ^ (4 : ℝ)) ∂TauCeti.multHaar by
        rw [lintegral_Iio_rpow_multHaar_ar one_pos two_pos,
          lintegral_Iio_rpow_multHaar_ar one_pos (by norm_num : (0 : ℝ) < 4), Real.one_rpow,
          Real.one_rpow, one_mul, one_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1; norm_num,
      ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with t ht
    rw [← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le 3)),
      ← ENNReal.ofReal_add (Real.rpow_nonneg ht.le 2) (Real.rpow_nonneg ht.le 4)]
    congr 1; norm_cast; ring
  have hI : ∫⁻ t, (ENNReal.ofReal (t ^ (1 : ℝ)) * C.eFunctional t (C.fstToSum 1)) ^ (2 : ℝ)
      ∂TauCeti.multHaar = ENNReal.ofReal (1 / 12 : ℝ) := by
    rw [hcongr, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd_eq,
      ← ENNReal.ofReal_sub (3 / 4 : ℝ) (by norm_num)]; congr 1; norm_num
  have hE_val : C.approxScaleENorm 1 2 (C.fstToSum 1) =
      ENNReal.ofReal ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [C.approxScaleENorm_of_ne_zero_ne_top 1 (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]; rw [hI, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hmem : C.fstToSum (1 : ℝ) ∈ C.approxScaleSubgroup 1 2 := by
    rw [C.mem_approxScaleSubgroup_iff, hE_val]; exact ENNReal.ofReal_lt_top
  have hnorm : ‖(⟨C.fstToSum 1, hmem⟩ : C.ApproxScaleSpace 1 2)‖ = (1 / 12 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [ApproxScaleSpace.norm_def, hE_val, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨⟨C.fstToSum 1, hmem⟩, rfl, by rw [hnorm]; positivity, ?_⟩
  rw [hnorm, ← Real.rpow_natCast ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Non-degenerate witness on the identity group couple `(ℝ, ℝ)`: `1` lies in
`ApproxScaleSpace 1 2` with `0 < ‖x‖` and `12 * ‖x‖ ^ 2 = 1`. -/
theorem approxScaleSpace_real_witness :
    let C : GroupCouple ℝ ℝ ℝ :=
      { embed₀ := AddMonoidHom.id ℝ
        embed₁ := AddMonoidHom.id ℝ
        embed₀_injective := injective_id
        embed₁_injective := injective_id
        K₀ := 1
        K₁ := 1
        quasi₀ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
        quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ }
    ∃ x : C.ApproxScaleSpace 1 2,
      x.toSum = C.fstToSum (1 : ℝ) ∧ 0 < ‖x‖ ∧ 12 * ‖x‖ ^ 2 = 1 :=
  approxScaleSpace_diag_real_witness _ (fun _ ↦ rfl) (fun _ ↦ rfl)

end Reiteration

end GroupCouple

end Interpolation
