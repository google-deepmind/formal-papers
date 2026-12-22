/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.PosMartingale

/-!
# Cross-Variation and Elementary Generator Isometry for Positive-Time SHE Martingales

This file proves additivity, linearity, sample-path continuity, polarization cross-variation, and
the $L^2$-inner-product isometry on elementary generators `ProbabilityTheory.OrthoGen` for any
`ProbabilityTheory.IsPosTimeSheMartingale`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

section Basic

variable {Ω : Type*}

/-- Additivity of `shePosLinearMartingale` over adjacent positive intervals. -/
lemma shePosLinearMartingale_add_adjacent {T α a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ T) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (om : Ω) :
    shePosLinearMartingale α a Z φ c om =
      shePosLinearMartingale α a Z φ b om + shePosLinearMartingale α b Z φ c om := by
  have hac : a ≤ c := hab.trans hbc
  have hb_pos : 0 < b := ha.trans_le hab
  rw [shePosLinearMartingale_of_mem α a Z φ ⟨ha, hac, hc⟩ om,
    shePosLinearMartingale_of_mem α a Z φ ⟨ha, hab, hbc.trans hc⟩ om,
    shePosLinearMartingale_of_mem α b Z φ ⟨hb_pos, hbc, hc⟩ om]
  have hφ''_c : Continuous (deriv (deriv φ)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
  have hcont := continuous_lineSpatialPairing_Ioc ha hc (Z om) hφ''_c hsupp.deriv.deriv
  let clamp : ℝ → Icc a c := fun r ↦
    ⟨max a (min c r), le_max_left _ _, max_le hac (min_le_left _ _)⟩
  have hint_sub : ∀ u v, u ∈ Icc a c → v ∈ Icc a c →
      IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))) volume u v :=
    fun u v hu hv ↦ by
      refine ((hcont.comp (by fun_prop : Continuous clamp)).intervalIntegrable u v).congr
        fun s hs ↦ ?_
      have hsac : s ∈ Icc a c := by
        rcases le_total u v with huv | hvu
        · rw [uIoc_of_le huv] at hs; exact ⟨hu.1.trans hs.1.le, hs.2.trans hv.2⟩
        · rw [uIoc_of_ge hvu] at hs; exact ⟨hv.1.trans hs.1.le, hs.2.trans hu.2⟩
      have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hsac.1, hsac.2.trans hc⟩
      rw [dite_eq_left hsIoc]
      have hcl : clamp s = ⟨s, hsac⟩ := by
        ext; dsimp only [clamp]; rw [min_eq_right hsac.2, max_eq_right hsac.1]
      dsimp only [Function.comp_apply]; rw [hcl]
  rw [(intervalIntegral.integral_add_adjacent_intervals
    (hint_sub a b ⟨le_rfl, hac⟩ ⟨hab, hbc⟩)
    (hint_sub b c ⟨hab, hbc⟩ ⟨hac, le_rfl⟩)).symm]; ring

/-- At the left endpoint, `shePosLinearMartingale` vanishes identically. -/
lemma shePosLinearMartingale_self {T α a : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) (om : Ω) :
    shePosLinearMartingale α a Z φ a om = 0 := by
  rw [shePosLinearMartingale_of_mem α a Z φ ⟨ha, le_rfl, haT⟩ om,
    intervalIntegral.integral_same]; ring

/-- Continuous extension of `t ↦ shePosLinearMartingale α a Z φ t om` to all of `ℝ≥0` (zero on
`[0, a]`, constant on `[b, ∞)`). -/
def shePosLinearMartingaleExt {T : ℝ} (α a b : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ≥0) (om : Ω) : ℝ :=
  if (t : ℝ) ≤ a then 0 else shePosLinearMartingale α a Z φ (min (t : ℝ) b) om

lemma shePosLinearMartingaleExt_def {T : ℝ} (α a b : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ≥0) (om : Ω) :
    shePosLinearMartingaleExt α a b Z φ t om =
      if (t : ℝ) ≤ a then 0 else shePosLinearMartingale α a Z φ (min (t : ℝ) b) om := rfl

@[simp] lemma shePosLinearMartingaleExt_of_le {T : ℝ} (α a b : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) {t : ℝ≥0} (ht : (t : ℝ) ≤ a) (om : Ω) :
    shePosLinearMartingaleExt α a b Z φ t om = 0 := by
  rw [shePosLinearMartingaleExt_def, ite_eq_left ht]

private lemma continuous_jointEval_Ioc (T : ℝ) :
    Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × (Ioc (0 : ℝ) T × ℝ) ↦ q.1 q.2.1 q.2.2) :=
  continuous_eval.comp ((continuous_eval.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

/-- Sample-path continuity of `shePosLinearMartingaleExt` on `ℝ≥0`. -/
lemma continuous_shePosLinearMartingaleExt {T α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (om : Ω) :
    Continuous (fun t : ℝ≥0 ↦ shePosLinearMartingaleExt α a b Z φ t om) := by
  have hφ''_c : Continuous (deriv (deriv φ)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
  have hcont1 := continuous_lineSpatialPairing_Ioc ha hb (Z om) hφ.continuous hsupp
  have hcont2 := continuous_lineSpatialPairing_Ioc ha hb (Z om) hφ''_c hsupp.deriv.deriv
  let clamp : ℝ≥0 → Icc a b := fun t ↦
    ⟨max a (min b (t : ℝ)), le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_c : Continuous clamp := by fun_prop
  let g : ℝ → ℝ := fun r ↦ lineSpatialPairing
    (Z om ⟨max a (min b r), ha.trans_le (le_max_left _ _),
      (max_le hab (min_le_left _ _)).trans hb⟩) (deriv (deriv φ))
  have hg_c : Continuous g := hcont2.comp (by fun_prop : Continuous fun r : ℝ ↦
    (⟨max a (min b r), le_max_left _ _, max_le hab (min_le_left _ _)⟩ : Icc a b))
  have hint_c : Continuous (fun t : ℝ≥0 ↦ ∫ s in a..(clamp t).val, g s) :=
    (intervalIntegral.continuous_primitive (fun u v ↦ hg_c.intervalIntegrable u v) a).comp
      (continuous_subtypeVal.comp hclamp_c)
  have heq : (fun t : ℝ≥0 ↦ shePosLinearMartingaleExt α a b Z φ t om) =
      fun t ↦ lineSpatialPairing (Z om ⟨(clamp t).val, ha.trans_le (clamp t).property.1,
        (clamp t).property.2.trans hb⟩) φ -
        lineSpatialPairing (Z om ⟨a, ha, hab.trans hb⟩) φ -
        (α / 2) * ∫ s in a..(clamp t).val, g s := by
    ext t
    dsimp only [shePosLinearMartingaleExt]
    by_cases hta : (t : ℝ) ≤ a
    · rw [ite_eq_left hta]
      have hcl : (clamp t).val = a := by
        dsimp only [clamp]; rw [max_eq_left ((min_le_right _ _).trans hta)]
      have hcl_sub : (⟨(clamp t).val, ha.trans_le (clamp t).property.1,
          (clamp t).property.2.trans hb⟩ : Ioc (0 : ℝ) T) = ⟨a, ha, hab.trans hb⟩ := Subtype.ext hcl
      rw [hcl_sub, hcl, intervalIntegral.integral_same]; ring
    · rw [ite_eq_right hta]
      have hat : a < (t : ℝ) := not_le.mp hta
      have hcl : (clamp t).val = min (t : ℝ) b := by
        dsimp only [clamp]; rw [min_comm, max_eq_right (le_min hat.le hab)]
      have hmem : 0 < a ∧ a ≤ min (t : ℝ) b ∧ min (t : ℝ) b ≤ T :=
        ⟨ha, le_min hat.le hab, (min_le_right _ _).trans hb⟩
      have hcl_sub : (⟨(clamp t).val, ha.trans_le (clamp t).property.1,
          (clamp t).property.2.trans hb⟩ : Ioc (0 : ℝ) T) =
          ⟨min (t : ℝ) b, ha.trans_le hmem.2.1, hmem.2.2⟩ := Subtype.ext hcl
      rw [shePosLinearMartingale_of_mem α a Z φ hmem om, hcl_sub, hcl]
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (le_min hat.le hab)] at hs
      have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hs.1, hs.2.trans ((min_le_right _ _).trans hb)⟩
      rw [dite_eq_left hsIoc]
      have hms : max a (min b s) = s := by
        rw [min_eq_right (hs.2.trans (min_le_right _ _)), max_eq_right hs.1]
      have hsub : (⟨s, hsIoc⟩ : Ioc (0 : ℝ) T) =
          ⟨max a (min b s), ha.trans_le (le_max_left _ _),
            (max_le hab (min_le_left _ _)).trans hb⟩ := Subtype.ext hms.symm
      dsimp only [g]; rw [hsub]
  rw [heq]
  exact ((hcont1.comp hclamp_c).sub continuous_const).sub (continuous_const.mul hint_c)

/-- Additivity of `shePosLinearMartingale` in the smooth compactly supported test function. -/
lemma shePosLinearMartingale_add_test {T α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiff ℝ ∞ φ₁) (hsupp₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ ∞ φ₂) (hsupp₂ : HasCompactSupport φ₂) (om : Ω) :
    shePosLinearMartingale α a Z (φ₁ + φ₂) b om =
      shePosLinearMartingale α a Z φ₁ b om + shePosLinearMartingale α a Z φ₂ b om := by
  rw [shePosLinearMartingale_of_mem α a Z (φ₁ + φ₂) ⟨ha, hab, hb⟩ om,
    shePosLinearMartingale_of_mem α a Z φ₁ ⟨ha, hab, hb⟩ om,
    shePosLinearMartingale_of_mem α a Z φ₂ ⟨ha, hab, hb⟩ om]
  have hpair_add : ∀ (t : Ioc (0 : ℝ) T) (ψ₁ ψ₂ : ℝ → ℝ), Continuous ψ₁ → HasCompactSupport ψ₁ →
      Continuous ψ₂ → HasCompactSupport ψ₂ →
      lineSpatialPairing (Z om t) (ψ₁ + ψ₂) =
        lineSpatialPairing (Z om t) ψ₁ + lineSpatialPairing (Z om t) ψ₂ :=
    fun t ψ₁ ψ₂ h1 s1 h2 s2 ↦ by
      simp only [lineSpatialPairing_def, Pi.add_apply, mul_add]
      exact integral_add (((Z om t).continuous.mul h1).integrable_of_hasCompactSupport s1.mul_left)
        (((Z om t).continuous.mul h2).integrable_of_hasCompactSupport s2.mul_left)
  have hdd : deriv (deriv (φ₁ + φ₂)) = deriv (deriv φ₁) + deriv (deriv φ₂) := by
    have hd1 : deriv (φ₁ + φ₂) = deriv φ₁ + deriv φ₂ := funext fun x ↦
      deriv_add (hφ₁.differentiable (by simp) x) (hφ₂.differentiable (by simp) x)
    rw [hd1]
    exact funext fun x ↦ deriv_add
      ((contDiff_infty_iff_deriv.mp hφ₁).2.differentiable (by simp) x)
      ((contDiff_infty_iff_deriv.mp hφ₂).2.differentiable (by simp) x)
  rw [hpair_add _ φ₁ φ₂ hφ₁.continuous hsupp₁ hφ₂.continuous hsupp₂,
    hpair_add _ φ₁ φ₂ hφ₁.continuous hsupp₁ hφ₂.continuous hsupp₂, hdd]
  have hφ₁''_c : Continuous (deriv (deriv φ₁)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ₁).2).2.continuous
  have hφ₂''_c : Continuous (deriv (deriv φ₂)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ₂).2).2.continuous
  have hcongr : ∀ s ∈ uIcc a b, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (deriv (deriv φ₁) + deriv (deriv φ₂)) =
      lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ₁)) +
      lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ₂)) :=
    fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hs.1, hs.2.trans hb⟩
      rw [dite_eq_left hsIoc]
      exact hpair_add ⟨s, hsIoc⟩ _ _ hφ₁''_c hsupp₁.deriv.deriv hφ₂''_c hsupp₂.deriv.deriv
  have hint_fn : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) ψ) volume a b := fun ψ hψ hsψ ↦ by
    have hcont := continuous_lineSpatialPairing_Ioc ha hb (Z om) hψ hsψ
    let clamp : ℝ → Icc a b := fun r ↦
      ⟨max a (min b r), le_max_left _ _, max_le hab (min_le_left _ _)⟩
    refine ((hcont.comp (by fun_prop : Continuous clamp)).intervalIntegrable a b).congr
      fun s hs ↦ ?_
    rw [uIoc_of_le hab] at hs
    have hsab : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hsab.1, hsab.2.trans hb⟩
    rw [dite_eq_left hsIoc]
    have hcl : clamp s = ⟨s, hsab⟩ := by
      ext; dsimp only [clamp]; rw [min_eq_right hsab.2, max_eq_right hsab.1]
    dsimp only [Function.comp_apply]; rw [hcl]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (hint_fn _ hφ₁''_c hsupp₁.deriv.deriv)
      (hint_fn _ hφ₂''_c hsupp₂.deriv.deriv)]; ring

/-- Scalar homogeneity of `shePosLinearMartingale` in the test function. -/
lemma shePosLinearMartingale_smul_test {T α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (c : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (om : Ω) :
    shePosLinearMartingale α a Z (c • φ) b om = c * shePosLinearMartingale α a Z φ b om := by
  rw [shePosLinearMartingale_of_mem α a Z (c • φ) ⟨ha, hab, hb⟩ om,
    shePosLinearMartingale_of_mem α a Z φ ⟨ha, hab, hb⟩ om]
  have hpair : ∀ (f ψ : ℝ → ℝ), lineSpatialPairing f (c • ψ) = c * lineSpatialPairing f ψ :=
    fun f ψ ↦ by
      simp only [lineSpatialPairing_def, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]; congr 1; ext x; ring
  have hdd : deriv (deriv (c • φ)) = c • deriv (deriv φ) := by
    have hd1 : deriv (c • φ) = c • deriv φ := funext fun x ↦
      deriv_const_smul c (hφ.differentiable (by simp) x)
    rw [hd1]
    exact funext fun x ↦
      deriv_const_smul c ((contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp) x)
  rw [hpair, hpair, hdd]; simp_rw [hpair]; rw [intervalIntegral.integral_const_mul]; ring

/-- Subtraction of `shePosLinearMartingale` in the test function. -/
lemma shePosLinearMartingale_sub_test {T α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiff ℝ ∞ φ₁) (hsupp₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ ∞ φ₂) (hsupp₂ : HasCompactSupport φ₂) (om : Ω) :
    shePosLinearMartingale α a Z (φ₁ - φ₂) b om =
      shePosLinearMartingale α a Z φ₁ b om - shePosLinearMartingale α a Z φ₂ b om := by
  have hsub : φ₁ - φ₂ = φ₁ + ((-1 : ℝ) • φ₂) := by ext x; simp [sub_eq_add_neg]
  have hcd : ContDiff ℝ ∞ ((-1 : ℝ) • φ₂) := by
    have h := hφ₂.const_smul (-1 : ℝ); exact h
  rw [hsub, shePosLinearMartingale_add_test ha hab hb Z hφ₁ hsupp₁ hcd hsupp₂.smul_left om,
    shePosLinearMartingale_smul_test ha hab hb Z (-1) hφ₂ om]; ring

end Basic

section CrossVariation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Helper: $L^2$-membership of `shePosLinearMartingale α a Z φ b` for any `0 < a ≤ b ≤ T`. -/
lemma memLp_shePosLinearMartingale {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    MemLp (shePosLinearMartingale α a Z φ b) 2 μ := by
  rcases eq_or_lt_of_le (hab.trans hb) with h_eq | haT
  · have hba : b = a := le_antisymm (hb.trans h_eq.symm.le) hab
    rw [hba, show shePosLinearMartingale α a Z φ a = 0 from
      funext (shePosLinearMartingale_self ha (hab.trans hb) Z φ)]
    exact MemLp.zero
  · exact (hZ.martingale a ⟨ha, haT⟩ φ hφ hsupp).1 b ⟨hab, hb⟩

/-- Helper: a.e. `ℱ b`-measurability of `shePosLinearMartingale α a Z φ b`. -/
lemma ae_measurable_shePosLinearMartingale {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ U : Ω → ℝ, Measurable[ℱ b] U ∧ shePosLinearMartingale α a Z φ b =ᵐ[μ] U := by
  rcases eq_or_lt_of_le (hab.trans hb) with h_eq | haT
  · have hba : b = a := le_antisymm (hb.trans h_eq.symm.le) hab
    exact ⟨0, measurable_const, by
      rw [hba]
      exact EventuallyEq.of_eq (funext (shePosLinearMartingale_self ha (hab.trans hb) Z φ))⟩
  · exact (hZ.martingale a ⟨ha, haT⟩ φ hφ hsupp).2.1.2.1 b ⟨hab, hb⟩

/-- Ambient measurability of `shePosLinearMartingale α a Z φ b`. -/
lemma measurable_shePosLinearMartingale {T α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    Measurable (shePosLinearMartingale α a Z φ b) := by
  have hpair_m : ∀ (t : Ioc (0 : ℝ) T) (ψ : ℝ → ℝ), Continuous ψ → HasCompactSupport ψ →
      Measurable (fun om ↦ lineSpatialPairing (Z om t) ψ) := fun t ψ hψ hsψ ↦ by
    have hev_c : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × ℝ ↦ q.1 t q.2) :=
      continuous_eval.comp (((continuous_eval_const t).comp continuous_fst).prodMk continuous_snd)
    have hev : Measurable (fun p : Ω × ℝ ↦ Z p.1 t p.2 * ψ p.2) :=
      (hev_c.measurable.comp (hZm.prodMap measurable_id)).mul (hψ.measurable.comp measurable_snd)
    exact hev.stronglyMeasurable.integral_prod_right.measurable
  have hfn : shePosLinearMartingale α a Z φ b = fun om ↦
      lineSpatialPairing (Z om ⟨b, ha.trans_le hab, hb⟩) φ -
        lineSpatialPairing (Z om ⟨a, ha, hab.trans hb⟩) φ -
        (α / 2) * ∫ s in Ioc a b, lineSpatialPairing
          (Z om ⟨max a (min b s), ha.trans_le (le_max_left _ _),
            (max_le hab (min_le_left _ _)).trans hb⟩) (deriv (deriv φ)) := by
    ext om
    rw [shePosLinearMartingale_of_mem α a Z φ ⟨ha, hab, hb⟩ om,
      intervalIntegral.integral_of_le hab]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans hs.1, hs.2.trans hb⟩
    rw [dite_eq_left hsIoc]
    have hcl : (⟨max a (min b s), ha.trans_le (le_max_left _ _),
        (max_le hab (min_le_left _ _)).trans hb⟩ : Ioc (0 : ℝ) T) = ⟨s, hsIoc⟩ := by
      apply Subtype.ext; dsimp only; rw [min_eq_right hs.2, max_eq_right hs.1.le]
    rw [hcl]
  rw [hfn]
  have hφ''_c : Continuous (deriv (deriv φ)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
  have hint_m : Measurable (fun om ↦ ∫ s in Ioc a b, lineSpatialPairing
      (Z om ⟨max a (min b s), ha.trans_le (le_max_left _ _),
        (max_le hab (min_le_left _ _)).trans hb⟩) (deriv (deriv φ))) := by
    let clamp : ℝ → Ioc (0 : ℝ) T := fun s ↦
      ⟨max a (min b s), ha.trans_le (le_max_left _ _), (max_le hab (min_le_left _ _)).trans hb⟩
    have hcl_m : Measurable clamp :=
      (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurable_comp_iff.mp (by fun_prop)
    have hjoint : Measurable
        (fun p : (Ω × ℝ) × ℝ ↦ Z p.1.1 (clamp p.1.2) p.2 * deriv (deriv φ) p.2) := by
      have h1 : Measurable (fun p : (Ω × ℝ) × ℝ ↦ (Z p.1.1, (clamp p.1.2, p.2))) :=
        (hZm.comp (measurable_fst.comp measurable_fst)).prodMk
          ((hcl_m.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      exact ((continuous_jointEval_Ioc T).measurable.comp h1).mul
        (hφ''_c.measurable.comp measurable_snd)
    exact (hjoint.stronglyMeasurable.integral_prod_right).integral_prod_right.measurable
  exact ((hpair_m _ φ hφ.continuous hsupp).sub (hpair_m _ φ hφ.continuous hsupp)).sub
    (measurable_const.mul hint_m)

/-- Conditional expectation of `shePosLinearMartingale α a Z φ b` given `ℱ a` vanishes a.s. -/
lemma condExp_shePosLinearMartingale_eq_zero {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    μ[shePosLinearMartingale α a Z φ b | ℱ a] =ᵐ[μ] 0 := by
  rcases eq_or_lt_of_le (hab.trans hb) with h_eq | haT
  · have hba : b = a := le_antisymm (hb.trans h_eq.symm.le) hab
    rw [hba, show shePosLinearMartingale α a Z φ a = 0 from
      funext (shePosLinearMartingale_self ha (hab.trans hb) Z φ)]
    exact EventuallyEq.of_eq condExp_zero
  · obtain ⟨_, hMmart, _⟩ := hZ.martingale a ⟨ha, haT⟩ φ hφ hsupp
    exact (hMmart.2.2 a ⟨le_rfl, haT.le⟩ b ⟨hab, hb⟩ hab).trans
      (EventuallyEq.of_eq (funext (shePosLinearMartingale_self ha haT.le Z φ)))

/-- Conditional variance of `shePosLinearMartingale α a Z φ b` given `ℱ a`. -/
lemma condExp_shePosLinearMartingale_sq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    μ[(fun om ↦ shePosLinearMartingale α a Z φ b om ^ 2) | ℱ a] =ᵐ[μ]
      μ[(fun om ↦ lam ^ 2 * ∫ s in a..b, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ x ^ 2)) | ℱ a] := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rcases eq_or_lt_of_le (hab.trans hb) with h_eq | haT
  · have hba : b = a := le_antisymm (hb.trans h_eq.symm.le) hab
    rw [hba]
    have h1 : (fun om ↦ shePosLinearMartingale α a Z φ a om ^ 2) = 0 := by
      ext om; simp [shePosLinearMartingale_self ha (hab.trans hb) Z φ om]
    have h2 : (fun om ↦ lam ^ 2 * ∫ s in a..a, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ x ^ 2)) = 0 := by ext om; simp
    rw [h1, h2]
  · obtain ⟨hMlp, _, hQmart⟩ := hZ.martingale a ⟨ha, haT⟩ φ hφ hsupp
    have hQ0 : shePosQuadMartingale α lam a Z φ a = 0 := by
      ext om
      rw [Pi.zero_apply, shePosQuadMartingale_of_mem α lam a Z φ ⟨ha, le_rfl, haT.le⟩ om,
        shePosLinearMartingale_self ha haT.le Z φ om, intervalIntegral.integral_same]; ring
    have hQce : μ[shePosQuadMartingale α lam a Z φ b | ℱ a] =ᵐ[μ] 0 :=
      (hQmart.2.2 a ⟨le_rfl, haT.le⟩ b ⟨hab, hb⟩ hab).trans (EventuallyEq.of_eq hQ0)
    have hA_eq : (fun om ↦ lam ^ 2 * ∫ s in a..b, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2)) =
        (fun om ↦ shePosLinearMartingale α a Z φ b om ^ 2) -
          shePosQuadMartingale α lam a Z φ b := by
      ext om; rw [Pi.sub_apply, shePosQuadMartingale_of_mem α lam a Z φ ⟨ha, hab, hb⟩ om]; ring
    rw [hA_eq]
    refine ((condExp_sub (hMlp b ⟨hab, hb⟩).integrable_sq
      (hQmart.1 b ⟨hab, hb⟩) (ℱ a)).trans ?_).symm
    filter_upwards [hQce] with om hom; simp [hom]

/-- Fubini identity and integrability for the quadratic cross-variation bracket. -/
lemma integrable_quadBracket_and_fubini {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hsupp₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ ∞ φ₂) (hsupp₂ : HasCompactSupport φ₂) :
    Integrable (fun om ↦ lam ^ 2 * ∫ s in a..b, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
      (fun x ↦ φ₁ x * φ₂ x)) μ ∧
    ∀ (W : Ω → ℝ), MemLp W ⊤ μ →
      ∫ om, W om * (lam ^ 2 * ∫ s in a..b, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ₁ x * φ₂ x)) ∂μ =
      ∫ p : (ℝ × ℝ) × Ω, (if h : p.1.1 ∈ Ioc a b then
        W p.2 * lam ^ 2 * (Z p.2 ⟨p.1.1, ha.trans h.1, h.2.trans hb⟩ p.1.2) ^ 2 *
          (φ₁ p.1.2 * φ₂ p.1.2) else 0) ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  obtain ⟨R₁, _, h0₁⟩ := exists_support_radius hsupp₁
  obtain ⟨R₂, _, _⟩ := exists_support_radius hsupp₂
  let R : ℝ := max R₁ R₂
  have hR : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨M, _, hbd⟩ := hZ.local_L2 a R ha hR
  obtain ⟨C₁, hC₁⟩ := hφ₁.continuous.bounded_above_of_compact_support hsupp₁
  obtain ⟨C₂, hC₂⟩ := hφ₂.continuous.bounded_above_of_compact_support hsupp₂
  let B : ℝ := max C₁ 0 * max C₂ 0
  let clamp : ℝ → Ioc (0 : ℝ) T := fun r ↦
    ⟨max a (min T r), ha.trans_le (le_max_left _ _), max_le (hab.trans hb) (min_le_left _ _)⟩
  have hclamp_m : Measurable clamp :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurable_comp_iff.mp (by fun_prop)
  have hZeval_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clamp p.1.1) p.1.2) := by
    have h1 : Measurable (fun p : (ℝ × ℝ) × Ω ↦ (Z p.2, (clamp p.1.1, p.1.2))) :=
      (hZ.measurable.comp measurable_snd).prodMk
        ((hclamp_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))
    exact (continuous_jointEval_Ioc T).measurable.comp h1
  let F : (ℝ × ℝ) × Ω → ℝ := fun p ↦
    if p.1.1 ∈ Ioc a b then lam ^ 2 * (Z p.2 (clamp p.1.1) p.1.2) ^ 2 * (φ₁ p.1.2 * φ₂ p.1.2)
    else 0
  have hF_m : Measurable F :=
    (((measurable_const.mul (hZeval_m.pow_const 2)).mul
      ((hφ₁.continuous.measurable.comp (measurable_snd.comp measurable_fst)).mul
        (hφ₂.continuous.measurable.comp (measurable_snd.comp measurable_fst))))).ite
      (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)) measurable_const
  have hF_zero : ∀ z : ℝ × ℝ, z ∉ Ioc a b ×ˢ Icc (-R) R → ∀ om, F (z, om) = 0 := fun z hz om ↦ by
    dsimp only [F]
    by_cases h1 : z.1 ∈ Ioc a b
    · have h2 : z.2 ∉ Icc (-R) R := fun h2 ↦ hz ⟨h1, h2⟩
      have hgt : R < |z.2| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at h2
        rcases h2 with hlt | hgt
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs z.2)
        · exact lt_of_lt_of_le (by linarith) (le_abs_self z.2)
      rw [ite_eq_left h1, h0₁ z.2 (lt_of_le_of_lt (le_max_left _ _) hgt), zero_mul, mul_zero]
    · exact ite_eq_right h1
  have hvol : ν (Ioc a b ×ˢ Icc (-R) R) < (⊤ : ℝ≥0∞) := by
    dsimp only [ν]
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
      Real.volume_Ioc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hF_int : Integrable F (ν.prod μ) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_m.eNorm.aemeasurable]
    have hinner : ∀ z : ℝ × ℝ, ∫⁻ om, ‖F (z, om)‖ₑ ∂μ ≤
        (Ioc a b ×ˢ Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal (lam ^ 2 * B * M)) z := fun z ↦ by
      by_cases hz : z ∈ Ioc a b ×ˢ Icc (-R) R
      · rw [indicator_of_mem hz]
        have hcl : clamp z.1 = ⟨z.1, ha.trans hz.1.1, hz.1.2.trans hb⟩ := by
          ext; dsimp only [clamp]; rw [min_eq_right (hz.1.2.trans hb), max_eq_right hz.1.1.le]
        have hbdz := hbd (clamp z.1) z.2 (by rw [hcl]; exact hz.1.1.le) (abs_le.mpr hz.2)
        have hpt : ∀ om, ‖F (z, om)‖ₑ ≤
            ENNReal.ofReal ((lam ^ 2 * B) * (Z om (clamp z.1) z.2) ^ 2) := fun om ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [F]; rw [ite_eq_left hz.1, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_nonneg (sq_nonneg _), abs_mul]
          have h1 : |φ₁ z.2| ≤ max C₁ 0 :=
            (by simpa [Real.norm_eq_abs] using hC₁ z.2 : |φ₁ z.2| ≤ C₁).trans (le_max_left _ _)
          have h2 : |φ₂ z.2| ≤ max C₂ 0 :=
            (by simpa [Real.norm_eq_abs] using hC₂ z.2 : |φ₂ z.2| ≤ C₂).trans (le_max_left _ _)
          calc lam ^ 2 * Z om (clamp z.1) z.2 ^ 2 * (|φ₁ z.2| * |φ₂ z.2|)
              ≤ lam ^ 2 * Z om (clamp z.1) z.2 ^ 2 * B :=
                mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _))
                  (by positivity)
            _ = lam ^ 2 * B * Z om (clamp z.1) z.2 ^ 2 := by ring
        calc ∫⁻ om, ‖F (z, om)‖ₑ ∂μ
            ≤ ∫⁻ om, ENNReal.ofReal ((lam ^ 2 * B) * (Z om (clamp z.1) z.2) ^ 2) ∂μ :=
              lintegral_mono hpt
          _ = ENNReal.ofReal (∫ om, (lam ^ 2 * B) * (Z om (clamp z.1) z.2) ^ 2 ∂μ) :=
              (ofReal_integral_eq_lintegral_ofReal (hbdz.1.integrable_sq.const_mul _)
                (.of_forall fun _ ↦ by positivity)).symm
          _ ≤ ENNReal.ofReal (lam ^ 2 * B * M) := by
              rw [integral_const_mul]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbdz.2 (by positivity))
      · rw [indicator_of_notMem hz]; simp [hF_zero z hz]
    calc ∫⁻ z, ∫⁻ om, ‖F (z, om)‖ₑ ∂μ ∂ν
        ≤ ∫⁻ z, (Ioc a b ×ˢ Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal (lam ^ 2 * B * M)) z ∂ν :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (lam ^ 2 * B * M) * ν (Ioc a b ×ˢ Icc (-R) R) := by
          rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Icc), setLIntegral_const]
      _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  have hF_om_eq : ∀ om, (∫ z, F (z, om) ∂ν) = lam ^ 2 * ∫ s in a..b, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
      (fun x ↦ φ₁ x * φ₂ x) := fun om ↦ by
    have hF_om : Integrable (fun z ↦ F (z, om)) ν := by
      let ι : Icc a b → Ioc (0 : ℝ) T :=
          fun r ↦ ⟨r.val, ha.trans_le r.property.1, r.property.2.trans hb⟩
      have hι : Continuous ι := by fun_prop
      have hg_cont : Continuous (fun p : Icc a b × ℝ ↦
          (Z om (ι p.1) p.2) ^ 2 * (φ₁ p.2 * φ₂ p.2)) :=
        (((Z om).uncurry.continuous.comp (hι.prodMap continuous_id)).pow 2).mul
          ((hφ₁.continuous.mul hφ₂.continuous).comp continuous_snd)
      have hK_cpt : IsCompact ((univ : Set (Icc a b)) ×ˢ Icc (-R) R) :=
        isCompact_univ.prod isCompact_Icc
      obtain ⟨B₀, hB₀⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont.continuousOn
      refine ⟨(hF_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hpt : ∀ z, ‖F (z, om)‖ₑ ≤ (Ioc a b ×ˢ Icc (-R) R).indicator
          (fun _ ↦ ENNReal.ofReal (lam ^ 2 * max B₀ 0)) z := fun z ↦ by
        by_cases hz : z ∈ Ioc a b ×ˢ Icc (-R) R
        · rw [indicator_of_mem hz, Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcl : clamp z.1 = ⟨z.1, ha.trans hz.1.1, hz.1.2.trans hb⟩ := by
            ext; dsimp only [clamp]; rw [min_eq_right (hz.1.2.trans hb), max_eq_right hz.1.1.le]
          dsimp only [F]
          rw [ite_eq_left hz.1, hcl, mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hbdB₀ : |(Z om ⟨z.1, ha.trans hz.1.1, hz.1.2.trans hb⟩ z.2) ^ 2 *
              (φ₁ z.2 * φ₂ z.2)| ≤ B₀ := by
            simpa only [Real.norm_eq_abs, ι] using
              hB₀ (⟨z.1, hz.1.1.le, hz.1.2⟩, z.2) ⟨mem_univ _, hz.2⟩
          exact mul_le_mul_of_nonneg_left (hbdB₀.trans (le_max_left _ _)) (sq_nonneg _)
        · rw [indicator_of_notMem hz]; simp [hF_zero z hz]
      calc ∫⁻ z, ‖F (z, om)‖ₑ ∂ν
          ≤ ∫⁻ z, (Ioc a b ×ˢ Icc (-R) R).indicator
              (fun _ ↦ ENNReal.ofReal (lam ^ 2 * max B₀ 0)) z ∂ν := lintegral_mono hpt
        _ = ENNReal.ofReal (lam ^ 2 * max B₀ 0) * ν (Ioc a b ×ˢ Icc (-R) R) := by
            rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Icc), setLIntegral_const]
        _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
    dsimp only [ν] at hF_om ⊢
    rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hF_om, intervalIntegral.integral_of_le hab,
      ← integral_const_mul]
    have houter : ∀ s ∈ Ioi (0 : ℝ), (∫ x : ℝ, F ((s, x), om)) =
        (Ioc a b).indicator (fun s ↦ lam ^ 2 * lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ₁ x * φ₂ x)) s := fun s _ ↦ by
      by_cases hs : s ∈ Ioc a b
      · rw [indicator_of_mem hs]
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans hs.1, hs.2.trans hb⟩
        have hcl : clamp s = ⟨s, hsIoc⟩ := by
          ext; dsimp only [clamp]; rw [min_eq_right (hs.2.trans hb), max_eq_right hs.1.le]
        rw [dite_eq_left hsIoc]
        simp only [F, ite_eq_left hs, hcl, lineSpatialPairing_def, mul_assoc]
        rw [integral_const_mul]
      · rw [indicator_of_notMem hs]; simp only [F, ite_eq_right hs, integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi houter, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))]
  refine ⟨hF_int.integral_prod_right.congr (.of_forall hF_om_eq), fun W hW ↦ ?_⟩
  have hWF_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦ W p.2 * F p) (ν.prod μ) :=
    memLp_one_iff_integrable.mp
      ((memLp_top_comp_snd_spaceTime hW).mul (memLp_one_iff_integrable.mpr hF_int))
  have h1 := integral_prod_symm (fun p : (ℝ × ℝ) × Ω ↦ W p.2 * F p) hWF_int
  have h2 : (fun om ↦ ∫ z, W om * F (z, om) ∂ν) = fun om ↦
      W om * (lam ^ 2 * ∫ s in a..b, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ₁ x * φ₂ x)) := funext fun om ↦ by
    rw [integral_const_mul, hF_om_eq om]
  rw [← h2, ← h1]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [F]
  by_cases h : p.1.1 ∈ Ioc a b
  · rw [ite_eq_left h, dite_eq_left h]
    have hcl : clamp p.1.1 = ⟨p.1.1, ha.trans h.1, h.2.trans hb⟩ := by
      ext; dsimp only [clamp]; rw [min_eq_right (h.2.trans hb), max_eq_right h.1.le]
    rw [hcl]; ring
  · rw [ite_eq_right h, dite_eq_right h, mul_zero]

/-- Conditional cross-variation of `shePosLinearMartingale` (by polarization). -/
lemma condExp_shePosLinearMartingale_mul {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hsupp₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ ∞ φ₂) (hsupp₂ : HasCompactSupport φ₂) :
    μ[(fun om ↦ shePosLinearMartingale α a Z φ₁ b om *
        shePosLinearMartingale α a Z φ₂ b om) | ℱ a] =ᵐ[μ]
      μ[(fun om ↦ lam ^ 2 * ∫ s in a..b, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ₁ x * φ₂ x)) | ℱ a] := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let M : (ℝ → ℝ) → Ω → ℝ := fun φ ↦ shePosLinearMartingale α a Z φ b
  let A : (ℝ → ℝ) → (ℝ → ℝ) → Ω → ℝ := fun ψ₁ ψ₂ om ↦
    lam ^ 2 * ∫ s in a..b, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
      (fun x ↦ ψ₁ x * ψ₂ x)
  let Asq : (ℝ → ℝ) → Ω → ℝ := fun ψ om ↦
    lam ^ 2 * ∫ s in a..b, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
      (fun x ↦ ψ x ^ 2)
  have hAsq_eq : ∀ ψ, Asq ψ = A ψ ψ := fun ψ ↦ funext fun om ↦ by
    simp only [Asq, A, sq]
  have hpol_M : (fun om ↦ M φ₁ om * M φ₂ om) =
      (1 / 4 : ℝ) • ((fun om ↦ M (φ₁ + φ₂) om ^ 2) - (fun om ↦ M (φ₁ - φ₂) om ^ 2)) := by
    ext om; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, M]
    rw [shePosLinearMartingale_add_test ha hab hb Z hφ₁ hsupp₁ hφ₂ hsupp₂ om,
      shePosLinearMartingale_sub_test ha hab hb Z hφ₁ hsupp₁ hφ₂ hsupp₂ om]; ring
  have hpol_A : A φ₁ φ₂ = (1 / 4 : ℝ) • (Asq (φ₁ + φ₂) - Asq (φ₁ - φ₂)) := by
    rw [hAsq_eq, hAsq_eq]
    ext om; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, A]
    have hhint : ∀ ψ₁ ψ₂ : ℝ → ℝ, Continuous ψ₁ → HasCompactSupport ψ₁ → Continuous ψ₂ →
        HasCompactSupport ψ₂ →
        IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ ψ₁ x * ψ₂ x)) volume a b := fun ψ₁ ψ₂ h1 s1 h2 s2 ↦ by
      let Zsq : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
        ContinuousMap.curry ⟨fun p ↦ (Z om p.1 p.2) ^ 2, (Z om).uncurry.continuous.pow 2⟩
      have hcont := continuous_lineSpatialPairing_Ioc ha hb Zsq (h1.mul h2) s1.mul_right
      let clamp : ℝ → Icc a b := fun r ↦
        ⟨max a (min b r), le_max_left _ _, max_le hab (min_le_left _ _)⟩
      refine ((hcont.comp (by fun_prop : Continuous clamp)).intervalIntegrable a b).congr
        fun s hs ↦ ?_
      rw [uIoc_of_le hab] at hs
      have hsab : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
      have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hsab.1, hsab.2.trans hb⟩
      rw [dite_eq_left hsIoc]
      have hcl : clamp s = ⟨s, hsab⟩ := by
        ext; dsimp only [clamp]; rw [min_eq_right hsab.2, max_eq_right hsab.1]
      dsimp only [Function.comp_apply]; rw [hcl]; rfl
    have hsub_int := (intervalIntegral.integral_sub
      (hhint _ _ (hφ₁.add hφ₂).continuous (hsupp₁.add hsupp₂)
        (hφ₁.add hφ₂).continuous (hsupp₁.add hsupp₂))
      (hhint _ _ (hφ₁.sub hφ₂).continuous (hsupp₁.sub hsupp₂)
        (hφ₁.sub hφ₂).continuous (hsupp₁.sub hsupp₂))).symm
    rw [← mul_sub, hsub_int, ← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hs.1, hs.2.trans hb⟩
    rw [dite_eq_left hsIoc]; simp only [lineSpatialPairing_def]
    have hi1 : Integrable (fun x ↦ (Z om ⟨s, hsIoc⟩ x) ^ 2 *
        ((φ₁ x + φ₂ x) * (φ₁ x + φ₂ x))) (volume : Measure ℝ) :=
      (((Z om ⟨s, hsIoc⟩).continuous.pow 2).mul
        ((hφ₁.continuous.add hφ₂.continuous).mul
          (hφ₁.continuous.add hφ₂.continuous))).integrable_of_hasCompactSupport
        (hsupp₁.add hsupp₂).mul_right.mul_left
    have hi2 : Integrable (fun x ↦ (Z om ⟨s, hsIoc⟩ x) ^ 2 *
        ((φ₁ x - φ₂ x) * (φ₁ x - φ₂ x))) (volume : Measure ℝ) :=
      (((Z om ⟨s, hsIoc⟩).continuous.pow 2).mul
        ((hφ₁.continuous.sub hφ₂.continuous).mul
          (hφ₁.continuous.sub hφ₂.continuous))).integrable_of_hasCompactSupport
        (hsupp₁.sub hsupp₂).mul_right.mul_left
    rw [← integral_sub hi1 hi2, ← integral_const_mul]; congr 1; ext x; ring
  have hiMp :=
    (memLp_shePosLinearMartingale ha hab hb hZ (hφ₁.add hφ₂) (hsupp₁.add hsupp₂)).integrable_sq
  have hiMm :=
    (memLp_shePosLinearMartingale ha hab hb hZ (hφ₁.sub hφ₂) (hsupp₁.sub hsupp₂)).integrable_sq
  have hiAp : Integrable (Asq (φ₁ + φ₂)) μ := by
    rw [hAsq_eq]
    exact (integrable_quadBracket_and_fubini ha hab hb hZ (hφ₁.add hφ₂) (hsupp₁.add hsupp₂)
      (hφ₁.add hφ₂) (hsupp₁.add hsupp₂)).1
  have hiAm : Integrable (Asq (φ₁ - φ₂)) μ := by
    rw [hAsq_eq]
    exact (integrable_quadBracket_and_fubini ha hab hb hZ (hφ₁.sub hφ₂) (hsupp₁.sub hsupp₂)
      (hφ₁.sub hφ₂) (hsupp₁.sub hsupp₂)).1
  change μ[(fun om ↦ M φ₁ om * M φ₂ om) | ℱ a] =ᵐ[μ] μ[A φ₁ φ₂ | ℱ a]
  rw [hpol_M, hpol_A]
  refine (condExp_smul (1 / 4 : ℝ) _ (ℱ a)).trans ?_
  refine ((condExp_sub hiMp hiMm (ℱ a)).const_smul (1 / 4 : ℝ)).trans ?_
  refine (((condExp_shePosLinearMartingale_sq ha hab hb hZ (hφ₁.add hφ₂) (hsupp₁.add hsupp₂)).sub
    (condExp_shePosLinearMartingale_sq ha hab hb hZ (hφ₁.sub hφ₂) (hsupp₁.sub hsupp₂))).const_smul
      (1 / 4 : ℝ)).trans ?_
  refine (((condExp_sub hiAp hiAm (ℱ a)).symm).const_smul (1 / 4 : ℝ)).trans ?_
  exact (condExp_smul (1 / 4 : ℝ) _ (ℱ a)).symm

/-- Elementary generator for the orthogonal martingale-measure integral $\mathcal{I}_M$. -/
structure OrthoGen (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) where
  /-- Left time endpoint $a > 0$. -/
  a : ℝ
  /-- Right time endpoint $b \le T$. -/
  b : ℝ
  /-- Strict positivity $0 < a$. -/
  ha : 0 < a
  /-- Non-empty interval $a \le b$. -/
  hab : a ≤ b
  /-- Upper bound $b \le T$. -/
  hb : b ≤ T
  /-- Smooth compactly supported spatial test function $\varphi \in C_c^\infty(\mathbb{R})$. -/
  φ : ℝ → ℝ
  /-- Smoothness of $\varphi$. -/
  hφ : ContDiff ℝ ∞ φ
  /-- Compact support of $\varphi$. -/
  hsupp : HasCompactSupport φ
  /-- Bounded $\mathcal{F}_a$-measurable amplitude $Y$. -/
  Y : Ω → ℝ
  /-- $\mathcal{F}_a$-measurability of $Y$. -/
  hYm : Measurable[ℱ a] Y
  /-- Essential boundedness of $Y$. -/
  hYinf : MemLp Y ⊤ μ

/-- Space-time integrand represented by an `OrthoGen`. -/
def OrthoGen.fn {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (g : OrthoGen μ ℱ T α lam Z) (p : (ℝ × ℝ) × Ω) : ℝ :=
  if h : p.1.1 ∈ Ioc g.a g.b then
    lam * Z p.2 ⟨p.1.1, g.ha.trans h.1, h.2.trans g.hb⟩ p.1.2 * g.φ p.1.2 * g.Y p.2
  else 0

lemma OrthoGen.fn_def {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (g : OrthoGen μ ℱ T α lam Z) (p : (ℝ × ℝ) × Ω) :
    g.fn p = if h : p.1.1 ∈ Ioc g.a g.b then
      lam * Z p.2 ⟨p.1.1, g.ha.trans h.1, h.2.trans g.hb⟩ p.1.2 * g.φ p.1.2 * g.Y p.2
    else 0 := rfl

/-- Elementary stochastic integral value of an `OrthoGen`. -/
def OrthoGen.val {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (g : OrthoGen μ ℱ T α lam Z) (om : Ω) : ℝ :=
  g.Y om * shePosLinearMartingale α g.a Z g.φ g.b om

lemma OrthoGen.val_def {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (g : OrthoGen μ ℱ T α lam Z) (om : Ω) :
    g.val om = g.Y om * shePosLinearMartingale α g.a Z g.φ g.b om := rfl

/-- `OrthoGen.fn` belongs to $L^2(\nu \otimes \mu)$. -/
lemma OrthoGen.fnMemLp {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (g : OrthoGen μ ℱ T α lam Z) : MemLp g.fn 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  obtain ⟨R, hR1, h0⟩ := exists_support_radius g.hsupp
  have hR : 0 < R := by linarith
  obtain ⟨M, _, hbd⟩ := hZ.local_L2 g.a R g.ha hR
  obtain ⟨Cφ, hCφ⟩ := g.hφ.continuous.bounded_above_of_compact_support g.hsupp
  let Mφ : ℝ := max Cφ 0
  have hY_bd : ∀ᵐ om ∂μ, |g.Y om| ≤ (eLpNormEssSup g.Y μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g.Y) (μ := μ)] with om hom
    have hfin : eLpNormEssSup g.Y μ ≠ ⊤ := by
      rw [← eLpNorm_exponent_top g.hYinf.aestronglyMeasurable]; exact g.hYinf.eLpNorm_ne_top
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin, ← Real.eNorm_eq_ofReal_abs]
    exact hom
  let MY : ℝ := (eLpNormEssSup g.Y μ).toReal
  let clamp : ℝ → Ioc (0 : ℝ) T := fun r ↦
    ⟨max g.a (min T r), g.ha.trans_le (le_max_left _ _),
      max_le (g.hab.trans g.hb) (min_le_left _ _)⟩
  have hclamp_m : Measurable clamp :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurable_comp_iff.mp (by fun_prop)
  have hZeval_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clamp p.1.1) p.1.2) := by
    have h1 : Measurable (fun p : (ℝ × ℝ) × Ω ↦ (Z p.2, (clamp p.1.1, p.1.2))) :=
      (hZ.measurable.comp measurable_snd).prodMk
        ((hclamp_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))
    exact (continuous_jointEval_Ioc T).measurable.comp h1
  have hfn_eq : g.fn = fun p ↦ if p.1.1 ∈ Ioc g.a g.b then
      lam * Z p.2 (clamp p.1.1) p.1.2 * g.φ p.1.2 * g.Y p.2 else 0 := by
    ext p; dsimp only [OrthoGen.fn]
    by_cases h : p.1.1 ∈ Ioc g.a g.b
    · rw [dite_eq_left h, ite_eq_left h]
      have hcl : clamp p.1.1 = ⟨p.1.1, g.ha.trans h.1, h.2.trans g.hb⟩ := by
        ext; dsimp only [clamp]; rw [min_eq_right (h.2.trans g.hb), max_eq_right h.1.le]
      rw [hcl]
    · rw [dite_eq_right h, ite_eq_right h]
  have hfn_m : Measurable g.fn := by
    rw [hfn_eq]
    exact (((measurable_const.mul hZeval_m).mul
      (g.hφ.continuous.measurable.comp (measurable_snd.comp measurable_fst))).mul
      ((g.hYm.mono (ℱ.le g.a) le_rfl).comp measurable_snd)).ite
      (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)) measurable_const
  refine (memLp_two_iff_integrable_sq hfn_m.aestronglyMeasurable).mpr
    ⟨(hfn_m.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ (hfn_m.pow_const 2).eNorm.aemeasurable]
  have hinner : ∀ z : ℝ × ℝ, ∫⁻ om, ‖g.fn (z, om) ^ 2‖ₑ ∂μ ≤
      (Ioc g.a g.b ×ˢ Icc (-R) R).indicator
        (fun _ ↦ ENNReal.ofReal (lam ^ 2 * Mφ ^ 2 * MY ^ 2 * M)) z := fun z ↦ by
    by_cases hz : z ∈ Ioc g.a g.b ×ˢ Icc (-R) R
    · rw [indicator_of_mem hz]
      have hbdz := hbd ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2 hz.1.1.le (abs_le.mpr hz.2)
      have hpt : (fun om ↦ ‖g.fn (z, om) ^ 2‖ₑ) ≤ᵐ[μ]
          fun om ↦ ENNReal.ofReal ((lam ^ 2 * Mφ ^ 2 * MY ^ 2) *
            (Z om ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2) ^ 2) := by
        filter_upwards [hY_bd] with om hom
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [OrthoGen.fn]; rw [dite_eq_left hz.1]
        have hφ2 : g.φ z.2 ^ 2 ≤ Mφ ^ 2 := by
          rw [← sq_abs (g.φ z.2)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((by simpa [Real.norm_eq_abs] using hCφ z.2 : |g.φ z.2| ≤ Cφ).trans (le_max_left _ _))
            2
        have hY2 : g.Y om ^ 2 ≤ MY ^ 2 := by
          rw [← sq_abs (g.Y om)]; exact pow_le_pow_left₀ (abs_nonneg _) hom 2
        calc (lam * Z om ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2 * g.φ z.2 * g.Y om) ^ 2
            = lam ^ 2 * (g.φ z.2 ^ 2 * g.Y om ^ 2) *
                (Z om ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2) ^ 2 := by ring
          _ ≤ lam ^ 2 * (Mφ ^ 2 * MY ^ 2) *
                (Z om ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul hφ2 hY2 (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
          _ = lam ^ 2 * Mφ ^ 2 * MY ^ 2 *
                (Z om ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2) ^ 2 := by ring
      calc ∫⁻ om, ‖g.fn (z, om) ^ 2‖ₑ ∂μ
          ≤ ∫⁻ om, ENNReal.ofReal ((lam ^ 2 * Mφ ^ 2 * MY ^ 2) *
              (Z om ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2) ^ 2) ∂μ :=
            lintegral_mono_ae hpt
        _ = ENNReal.ofReal (∫ om, (lam ^ 2 * Mφ ^ 2 * MY ^ 2) *
              (Z om ⟨z.1, g.ha.trans hz.1.1, hz.1.2.trans g.hb⟩ z.2) ^ 2 ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal (hbdz.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ by positivity)).symm
        _ ≤ ENNReal.ofReal (lam ^ 2 * Mφ ^ 2 * MY ^ 2 * M) := by
            rw [integral_const_mul]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbdz.2 (by positivity))
    · rw [indicator_of_notMem hz]
      have hzero : ∀ om, g.fn (z, om) = 0 := fun om ↦ by
        dsimp only [OrthoGen.fn]
        by_cases h1 : z.1 ∈ Ioc g.a g.b
        · have h2 : z.2 ∉ Icc (-R) R := fun h2 ↦ hz ⟨h1, h2⟩
          have hgt : R < |z.2| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at h2
            rcases h2 with hlt | hgt
            · exact lt_of_lt_of_le (by linarith) (neg_le_abs z.2)
            · exact lt_of_lt_of_le (by linarith) (le_abs_self z.2)
          rw [dite_eq_left h1, h0 z.2 hgt, mul_zero, zero_mul]
        · exact dite_eq_right h1
      simp [hzero]
  have hvol : ν (Ioc g.a g.b ×ˢ Icc (-R) R) < (⊤ : ℝ≥0∞) := by
    dsimp only [ν]
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi g.ha.le)),
      Real.volume_Ioc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc ∫⁻ z, ∫⁻ om, ‖g.fn (z, om) ^ 2‖ₑ ∂μ ∂ν
      ≤ ∫⁻ z, (Ioc g.a g.b ×ˢ Icc (-R) R).indicator
          (fun _ ↦ ENNReal.ofReal (lam ^ 2 * Mφ ^ 2 * MY ^ 2 * M)) z ∂ν := lintegral_mono hinner
    _ = ENNReal.ofReal (lam ^ 2 * Mφ ^ 2 * MY ^ 2 * M) * ν (Ioc g.a g.b ×ˢ Icc (-R) R) := by
        rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Icc), setLIntegral_const]
    _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

/-- `OrthoGen.val` belongs to $L^2(\mu)$. -/
lemma OrthoGen.valMemLp {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (g : OrthoGen μ ℱ T α lam Z) : MemLp g.val 2 μ :=
  g.hYinf.mul (memLp_shePosLinearMartingale g.ha g.hab g.hb hZ g.hφ g.hsupp)

/-- Elementary `OrthoGen` values have zero expectation. -/
lemma OrthoGen.integral_val_eq_zero {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (g : OrthoGen μ ℱ T α lam Z) : ∫ om, g.val om ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  have hMlp := memLp_shePosLinearMartingale g.ha g.hab g.hb hZ g.hφ g.hsupp
  have hce := condExp_mul_of_stronglyMeasurable_left (m := ℱ g.a) (μ := μ)
    g.hYm.stronglyMeasurable ((g.valMemLp hZ).integrable one_le_two) (hMlp.integrable one_le_two)
  rw [← integral_condExp (ℱ.le g.a)]
  refine integral_eq_zero_of_ae (hce.trans ?_)
  filter_upwards [condExp_shePosLinearMartingale_eq_zero g.ha g.hab g.hb hZ g.hφ g.hsupp]
    with om hom
  simp [hom]

/-- Inner-product isometry on any pair of `OrthoGen` elements. -/
theorem OrthoGen.integral_val_mul_val {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (g₁ g₂ : OrthoGen μ ℱ T α lam Z) :
    ∫ om, g₁.val om * g₂.val om ∂μ =
      ∫ p, g₁.fn p * g₂.fn p ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  -- Disjoint intervals: b₁ ≤ a₂ implies ∫ W * ΔM(a₁, b₁) * ΔM(a₂, b₂) = 0
  have hdisj : ∀ (a₁ b₁ a₂ b₂ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ T)
      (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ T) (_ : b₁ ≤ a₂)
      (φ₁ φ₂ : ℝ → ℝ) (hφ₁ : ContDiff ℝ ∞ φ₁) (hsupp₁ : HasCompactSupport φ₁)
      (hφ₂ : ContDiff ℝ ∞ φ₂) (hsupp₂ : HasCompactSupport φ₂)
      (W : Ω → ℝ) (hWm : Measurable[ℱ a₂] W) (hWinf : MemLp W ⊤ μ),
      ∫ om, (W om * shePosLinearMartingale α a₁ Z φ₁ b₁ om) *
        shePosLinearMartingale α a₂ Z φ₂ b₂ om ∂μ = 0 := by
    intro a₁ b₁ a₂ b₂ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hb₁a₂ φ₁ φ₂ hφ₁ hsupp₁ hφ₂ hsupp₂ W hWm hWinf
    have hM₁ := memLp_shePosLinearMartingale ha₁ hab₁ hb₁ hZ hφ₁ hsupp₁
    have hM₂ := memLp_shePosLinearMartingale ha₂ hab₂ hb₂ hZ hφ₂ hsupp₂
    obtain ⟨U₁, hU₁m, hU₁ae⟩ := ae_measurable_shePosLinearMartingale ha₁ hab₁ hb₁ hZ hφ₁ hsupp₁
    have hWM₁ : MemLp (fun om ↦ W om * shePosLinearMartingale α a₁ Z φ₁ b₁ om) 2 μ :=
      hWinf.mul hM₁
    have hcongr : (fun om ↦ (W om * shePosLinearMartingale α a₁ Z φ₁ b₁ om) *
          shePosLinearMartingale α a₂ Z φ₂ b₂ om) =ᵐ[μ]
        fun om ↦ (W om * U₁ om) * shePosLinearMartingale α a₂ Z φ₂ b₂ om := by
      filter_upwards [hU₁ae] with om hom; rw [hom]
    rw [integral_congr_ae hcongr, ← integral_condExp (ℱ.le a₂)]
    have hsm : StronglyMeasurable[ℱ a₂] (fun om ↦ W om * U₁ om) :=
      (hWm.mul (hU₁m.mono (ℱ.mono hb₁a₂) le_rfl)).stronglyMeasurable
    have hce := condExp_mul_of_stronglyMeasurable_left (m := ℱ a₂) (μ := μ)
      hsm ((hWM₁.integrable_mul hM₂).congr hcongr) (hM₂.integrable one_le_two)
    refine integral_eq_zero_of_ae (hce.trans ?_)
    filter_upwards [condExp_shePosLinearMartingale_eq_zero ha₂ hab₂ hb₂ hZ hφ₂ hsupp₂] with om hom
    simp [hom]
  -- Same interval: ∫ W * ΔM(a, b, φ₁) * ΔM(a, b, φ₂) = ∫_{Ioc a b} W * lam² Z² φ₁ φ₂
  have hsame : ∀ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
      (φ₁ φ₂ : ℝ → ℝ) (hφ₁ : ContDiff ℝ ∞ φ₁) (hsupp₁ : HasCompactSupport φ₁)
      (hφ₂ : ContDiff ℝ ∞ φ₂) (hsupp₂ : HasCompactSupport φ₂)
      (W : Ω → ℝ) (hWm : Measurable[ℱ a] W) (hWinf : MemLp W ⊤ μ),
      ∫ om, W om * (shePosLinearMartingale α a Z φ₁ b om *
        shePosLinearMartingale α a Z φ₂ b om) ∂μ =
      ∫ p : (ℝ × ℝ) × Ω, (if h : p.1.1 ∈ Ioc a b then
        W p.2 * lam ^ 2 * (Z p.2 ⟨p.1.1, ha.trans h.1, h.2.trans hb⟩ p.1.2) ^ 2 *
          (φ₁ p.1.2 * φ₂ p.1.2) else 0) ∂(ν.prod μ) := by
    intro a b ha hab hb φ₁ φ₂ hφ₁ hsupp₁ hφ₂ hsupp₂ W hWm hWinf
    have hM₁ := memLp_shePosLinearMartingale ha hab hb hZ hφ₁ hsupp₁
    have hM₂ := memLp_shePosLinearMartingale ha hab hb hZ hφ₂ hsupp₂
    have hM₁₂ : Integrable (fun om ↦ shePosLinearMartingale α a Z φ₁ b om *
        shePosLinearMartingale α a Z φ₂ b om) μ := hM₁.integrable_mul hM₂
    have hW_M₁₂ : Integrable (fun om ↦ W om * (shePosLinearMartingale α a Z φ₁ b om *
        shePosLinearMartingale α a Z φ₂ b om)) μ :=
      memLp_one_iff_integrable.mp (hWinf.mul (memLp_one_iff_integrable.mpr hM₁₂))
    obtain ⟨hA_int, hA_fub⟩ := integrable_quadBracket_and_fubini ha hab hb hZ hφ₁ hsupp₁ hφ₂ hsupp₂
    have hW_A : Integrable (fun om ↦ W om * (lam ^ 2 * ∫ s in a..b, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ₁ x * φ₂ x))) μ :=
      memLp_one_iff_integrable.mp (hWinf.mul (memLp_one_iff_integrable.mpr hA_int))
    have hce1 := condExp_mul_of_stronglyMeasurable_left (m := ℱ a) (μ := μ)
      hWm.stronglyMeasurable hW_M₁₂ hM₁₂
    have hce2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ a) (μ := μ)
      hWm.stronglyMeasurable hW_A hA_int
    have hce_eq := condExp_shePosLinearMartingale_mul ha hab hb hZ hφ₁ hsupp₁ hφ₂ hsupp₂
    rw [← integral_condExp (ℱ.le a)]
    have h1 : ∫ om, μ[(fun om ↦ W om * (shePosLinearMartingale α a Z φ₁ b om *
          shePosLinearMartingale α a Z φ₂ b om)) | ℱ a] om ∂μ =
        ∫ om, W om * μ[(fun om ↦ shePosLinearMartingale α a Z φ₁ b om *
          shePosLinearMartingale α a Z φ₂ b om) | ℱ a] om ∂μ :=
      integral_congr_ae hce1
    have h2 : ∫ om, W om * μ[(fun om ↦ shePosLinearMartingale α a Z φ₁ b om *
          shePosLinearMartingale α a Z φ₂ b om) | ℱ a] om ∂μ =
        ∫ om, W om * μ[(fun om ↦ lam ^ 2 * ∫ s in a..b, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ₁ x * φ₂ x)) | ℱ a] om ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hce_eq] with om hom; rw [hom]
    have h3 : ∫ om, W om * μ[(fun om ↦ lam ^ 2 * ∫ s in a..b, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ₁ x * φ₂ x)) | ℱ a] om ∂μ =
        ∫ om, μ[(fun om ↦ W om * (lam ^ 2 * ∫ s in a..b, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ₁ x * φ₂ x))) | ℱ a] om ∂μ :=
      (integral_congr_ae hce2).symm
    rw [h1, h2, h3, integral_condExp (ℱ.le a), hA_fub W hWinf]
  -- WLOG g₁.a ≤ g₂.a
  have hmain : ∀ (g₁ g₂ : OrthoGen μ ℱ T α lam Z), g₁.a ≤ g₂.a →
      ∫ om, g₁.val om * g₂.val om ∂μ = ∫ p, g₁.fn p * g₂.fn p ∂(ν.prod μ) := by
    intro g₁ g₂ ha₁₂
    let W : Ω → ℝ := fun om ↦ g₁.Y om * g₂.Y om
    have hWm : Measurable[ℱ g₂.a] W := (g₁.hYm.mono (ℱ.mono ha₁₂) le_rfl).mul g₂.hYm
    have hWinf : MemLp W ⊤ μ := g₁.hYinf.mul g₂.hYinf
    have hint_prod : ∀ (a₁ b₁ a₂ b₂ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ T)
        (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ T)
        (φ₁ φ₂ : ℝ → ℝ) (hφ₁ : ContDiff ℝ ∞ φ₁) (hsupp₁ : HasCompactSupport φ₁)
        (hφ₂ : ContDiff ℝ ∞ φ₂) (hsupp₂ : HasCompactSupport φ₂),
        Integrable (fun om ↦ W om * (shePosLinearMartingale α a₁ Z φ₁ b₁ om *
          shePosLinearMartingale α a₂ Z φ₂ b₂ om)) μ := by
      intro a₁ b₁ a₂ b₂ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ φ₁ φ₂ hφ₁ hsupp₁ hφ₂ hsupp₂
      have h12 := (memLp_shePosLinearMartingale ha₁ hab₁ hb₁ hZ hφ₁ hsupp₁).integrable_mul
        (memLp_shePosLinearMartingale ha₂ hab₂ hb₂ hZ hφ₂ hsupp₂)
      exact memLp_one_iff_integrable.mp (hWinf.mul (memLp_one_iff_integrable.mpr h12))
    rcases le_or_gt g₁.b g₂.a with hdisj_ab | hoverlap
    · -- Disjoint case: g₁.b ≤ g₂.a
      have hL : ∫ om, g₁.val om * g₂.val om ∂μ = 0 := by
        have hrew : (fun om ↦ g₁.val om * g₂.val om) =
            fun om ↦ (W om * shePosLinearMartingale α g₁.a Z g₁.φ g₁.b om) *
              shePosLinearMartingale α g₂.a Z g₂.φ g₂.b om := funext fun om ↦ by
          dsimp only [OrthoGen.val, W]; ring
        rw [hrew]
        exact hdisj g₁.a g₁.b g₂.a g₂.b g₁.ha g₁.hab g₁.hb g₂.ha g₂.hab g₂.hb hdisj_ab
          g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp W hWm hWinf
      have hR : ∫ p, g₁.fn p * g₂.fn p ∂(ν.prod μ) = 0 := by
        refine integral_eq_zero_of_ae (.of_forall fun p ↦ ?_)
        dsimp only [OrthoGen.fn]
        by_cases h1 : p.1.1 ∈ Ioc g₁.a g₁.b
        · have h2 : p.1.1 ∉ Ioc g₂.a g₂.b := fun h2 ↦ not_lt.mpr (h1.2.trans hdisj_ab) h2.1
          simp [h1, h2]
        · simp [h1]
      rw [hL, hR]
    · -- Overlapping case: g₁.a ≤ g₂.a < g₁.b
      rcases le_total g₁.b g₂.b with hb₁₂ | hb₂₁
      · -- Subcase A: g₁.a ≤ g₂.a < g₁.b ≤ g₂.b
        let f1 : Ω → ℝ := fun om ↦ W om * (shePosLinearMartingale α g₁.a Z g₁.φ g₂.a om *
          shePosLinearMartingale α g₂.a Z g₂.φ g₁.b om)
        let f2 : Ω → ℝ := fun om ↦ W om * (shePosLinearMartingale α g₁.a Z g₁.φ g₂.a om *
          shePosLinearMartingale α g₁.b Z g₂.φ g₂.b om)
        let f3 : Ω → ℝ := fun om ↦ W om * (shePosLinearMartingale α g₂.a Z g₁.φ g₁.b om *
          shePosLinearMartingale α g₁.b Z g₂.φ g₂.b om)
        let f4 : Ω → ℝ := fun om ↦ W om * (shePosLinearMartingale α g₂.a Z g₁.φ g₁.b om *
          shePosLinearMartingale α g₂.a Z g₂.φ g₁.b om)
        have hsplit : (fun om ↦ g₁.val om * g₂.val om) =
            fun om ↦ ((f1 om + f2 om) + f3 om) + f4 om := funext fun om ↦ by
          dsimp only [OrthoGen.val, W, f1, f2, f3, f4]
          rw [shePosLinearMartingale_add_adjacent g₁.ha ha₁₂ hoverlap.le g₁.hb Z g₁.hφ g₁.hsupp om,
            shePosLinearMartingale_add_adjacent g₂.ha hoverlap.le hb₁₂ g₂.hb Z g₂.hφ g₂.hsupp om]
          ring
        have hb₁_pos : 0 < g₁.b := g₂.ha.trans hoverlap
        have hi1 : Integrable f1 μ := hint_prod g₁.a g₂.a g₂.a g₁.b g₁.ha ha₁₂
          (hoverlap.le.trans g₁.hb) g₂.ha hoverlap.le g₁.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp
        have hi2 : Integrable f2 μ := hint_prod g₁.a g₂.a g₁.b g₂.b g₁.ha ha₁₂
          (hoverlap.le.trans g₁.hb) hb₁_pos hb₁₂ g₂.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp
        have hi3 : Integrable f3 μ := hint_prod g₂.a g₁.b g₁.b g₂.b g₂.ha hoverlap.le g₁.hb
          hb₁_pos hb₁₂ g₂.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp
        have hi4 : Integrable f4 μ := hint_prod g₂.a g₁.b g₂.a g₁.b g₂.ha hoverlap.le g₁.hb
          g₂.ha hoverlap.le g₁.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp
        rw [hsplit, integral_add (f := fun om ↦ (f1 om + f2 om) + f3 om) (g := f4)
            ((hi1.add hi2).add hi3) hi4,
          integral_add (f := fun om ↦ f1 om + f2 om) (g := f3) (hi1.add hi2) hi3,
          integral_add hi1 hi2]
        have hz1 : ∫ om, f1 om ∂μ = 0 := by
          simpa [f1, mul_assoc] using hdisj g₁.a g₂.a g₂.a g₁.b g₁.ha ha₁₂
            (hoverlap.le.trans g₁.hb) g₂.ha hoverlap.le g₁.hb le_rfl g₁.φ g₂.φ g₁.hφ g₁.hsupp
            g₂.hφ g₂.hsupp W hWm hWinf
        have hz2 : ∫ om, f2 om ∂μ = 0 := by
          simpa [f2, mul_assoc] using hdisj g₁.a g₂.a g₁.b g₂.b g₁.ha ha₁₂
            (hoverlap.le.trans g₁.hb) hb₁_pos hb₁₂ g₂.hb hoverlap.le g₁.φ g₂.φ g₁.hφ g₁.hsupp
            g₂.hφ g₂.hsupp W (hWm.mono (ℱ.mono hoverlap.le) le_rfl) hWinf
        have hz3 : ∫ om, f3 om ∂μ = 0 := by
          simpa [f3, mul_assoc] using hdisj g₂.a g₁.b g₁.b g₂.b g₂.ha hoverlap.le g₁.hb
            hb₁_pos hb₁₂ g₂.hb le_rfl g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp W
            (hWm.mono (ℱ.mono hoverlap.le) le_rfl) hWinf
        rw [hz1, hz2, hz3, add_zero, add_zero, zero_add]
        dsimp only [f4]
        rw [hsame g₂.a g₁.b g₂.ha hoverlap.le g₁.hb g₁.φ g₂.φ
          g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp W hWm hWinf]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [OrthoGen.fn, W]
        by_cases h : p.1.1 ∈ Ioc g₂.a g₁.b
        · have h1 : p.1.1 ∈ Ioc g₁.a g₁.b := ⟨ha₁₂.trans_lt h.1, h.2⟩
          have h2 : p.1.1 ∈ Ioc g₂.a g₂.b := ⟨h.1, h.2.trans hb₁₂⟩
          rw [dite_eq_left h, dite_eq_left h1, dite_eq_left h2]; ring
        · rw [dite_eq_right h]
          by_cases h1 : p.1.1 ∈ Ioc g₁.a g₁.b
          · have h2 : p.1.1 ∉ Ioc g₂.a g₂.b := fun h2 ↦ h ⟨h2.1, h1.2⟩
            rw [dite_eq_right h2, mul_zero]
          · rw [dite_eq_right h1, zero_mul]
      · -- Subcase B: g₁.a ≤ g₂.a ≤ g₂.b ≤ g₁.b
        let f1 : Ω → ℝ := fun om ↦ W om * (shePosLinearMartingale α g₁.a Z g₁.φ g₂.a om *
          shePosLinearMartingale α g₂.a Z g₂.φ g₂.b om)
        let f2 : Ω → ℝ := fun om ↦ W om * (shePosLinearMartingale α g₂.b Z g₁.φ g₁.b om *
          shePosLinearMartingale α g₂.a Z g₂.φ g₂.b om)
        let f3 : Ω → ℝ := fun om ↦ W om * (shePosLinearMartingale α g₂.a Z g₁.φ g₂.b om *
          shePosLinearMartingale α g₂.a Z g₂.φ g₂.b om)
        have hsplit : (fun om ↦ g₁.val om * g₂.val om) =
            fun om ↦ (f1 om + f2 om) + f3 om := funext fun om ↦ by
          dsimp only [OrthoGen.val, W, f1, f2, f3]
          rw [shePosLinearMartingale_add_adjacent g₁.ha ha₁₂ (g₂.hab.trans hb₂₁) g₁.hb
            Z g₁.hφ g₁.hsupp om,
            shePosLinearMartingale_add_adjacent g₂.ha g₂.hab hb₂₁ g₁.hb Z g₁.hφ g₁.hsupp om]
          ring
        have hb₂_pos : 0 < g₂.b := g₂.ha.trans_le g₂.hab
        have hi1 : Integrable f1 μ := hint_prod g₁.a g₂.a g₂.a g₂.b g₁.ha ha₁₂
          (g₂.hab.trans g₂.hb) g₂.ha g₂.hab g₂.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp
        have hi2 : Integrable f2 μ := hint_prod g₂.b g₁.b g₂.a g₂.b hb₂_pos hb₂₁ g₁.hb
          g₂.ha g₂.hab g₂.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp
        have hi3 : Integrable f3 μ := hint_prod g₂.a g₂.b g₂.a g₂.b g₂.ha g₂.hab g₂.hb
          g₂.ha g₂.hab g₂.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp
        rw [hsplit, integral_add (f := fun om ↦ f1 om + f2 om) (g := f3) (hi1.add hi2) hi3,
          integral_add hi1 hi2]
        have hz1 : ∫ om, f1 om ∂μ = 0 := by
          simpa [f1, mul_assoc] using hdisj g₁.a g₂.a g₂.a g₂.b g₁.ha ha₁₂ (g₂.hab.trans g₂.hb)
            g₂.ha g₂.hab g₂.hb le_rfl g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp W hWm hWinf
        have hz2 : ∫ om, f2 om ∂μ = 0 := by
          have hcomm : f2 = fun om ↦ (W om * shePosLinearMartingale α g₂.a Z g₂.φ g₂.b om) *
                shePosLinearMartingale α g₂.b Z g₁.φ g₁.b om := funext fun _ ↦ by
            dsimp only [f2]; ring
          rw [hcomm]
          exact hdisj g₂.a g₂.b g₂.b g₁.b g₂.ha g₂.hab g₂.hb hb₂_pos hb₂₁ g₁.hb le_rfl
            g₂.φ g₁.φ g₂.hφ g₂.hsupp g₁.hφ g₁.hsupp W (hWm.mono (ℱ.mono g₂.hab) le_rfl) hWinf
        rw [hz1, hz2, add_zero, zero_add]
        dsimp only [f3]
        rw [hsame g₂.a g₂.b g₂.ha g₂.hab g₂.hb g₁.φ g₂.φ g₁.hφ g₁.hsupp g₂.hφ g₂.hsupp W hWm hWinf]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [OrthoGen.fn, W]
        by_cases h : p.1.1 ∈ Ioc g₂.a g₂.b
        · have h1 : p.1.1 ∈ Ioc g₁.a g₁.b := ⟨ha₁₂.trans_lt h.1, h.2.trans hb₂₁⟩
          rw [dite_eq_left h, dite_eq_left h1, dite_eq_left h]; ring
        · rw [dite_eq_right h, dite_eq_right h, mul_zero]
  rcases le_total g₁.a g₂.a with h12 | h21
  · exact hmain g₁ g₂ h12
  · have hsym := hmain g₂ g₁ h21
    simpa [mul_comm] using hsym

end CrossVariation

end ProbabilityTheory
