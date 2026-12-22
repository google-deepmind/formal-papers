module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Binary Relative Entropy Inverses and Analytic Bounds

Analytic properties of `InformationTheory.binaryKL` on `unitInterval` and its upper and lower
sublevel inverses `binaryKLUpperInv` and `binaryKLLowerInv`: monotonicity, joint continuity,
right-limit formulas, Pinsker relaxations, and reverse `χ²` variance-dependent width lower bounds.

## Main declarations

* `InformationTheory.binaryKL_strictAnti_right`, `InformationTheory.binaryKL_strictMono_right`,
  `InformationTheory.binaryKL_anti_right_of_le`, `InformationTheory.binaryKL_mono_right_of_le`,
  `InformationTheory.binaryKL_strictAnti_left`, `InformationTheory.binaryKL_strictMono_left`,
  `InformationTheory.binaryKL_anti_left_of_le`, `InformationTheory.binaryKL_mono_left_of_le`:
  monotonicity and strict monotonicity of `binaryKL` in both arguments.
* `InformationTheory.continuous_binaryKL_right`, `InformationTheory.isClosed_binaryKL_sublevel`,
  `InformationTheory.isCompact_binaryKL_sublevel_real`,
  `InformationTheory.lowerSemicontinuous_binaryKL`,
  `InformationTheory.binaryKL_le_ofReal_sq_sub_div`: continuity, compactness of sublevels, joint
  lower semicontinuity, and the reverse `χ²` quadratic upper bound.
* `InformationTheory.binaryKLUpperInv`, `InformationTheory.binaryKLLowerInv`,
  `InformationTheory.binaryKL_le_iff_mem_Icc`, `InformationTheory.le_binaryKLUpperInv_iff`,
  `InformationTheory.binaryKLLowerInv_le_iff`, `InformationTheory.binaryKL_binaryKLUpperInv_eq`,
  `InformationTheory.binaryKL_binaryKLLowerInv_eq`: sublevel inverses, exact `iff`
  characterizations, reflection symmetry, boundary formulas, and attainment.
* `InformationTheory.binaryKLUpperInv_mono_left`, `InformationTheory.binaryKLLowerInv_mono_left`,
  `InformationTheory.binaryKLUpperInv_mono_right`, `InformationTheory.binaryKLLowerInv_anti_right`,
  `InformationTheory.continuous_binaryKLUpperInv`, `InformationTheory.continuous_binaryKLLowerInv`,
  `InformationTheory.binaryKLUpperInv_eq_sInf_gt`, `InformationTheory.binaryKLLowerInv_eq_sSup_gt`:
  monotonicity, joint continuity, measurability, and right-limit formulas.
* `InformationTheory.binaryKLUpperInv_le_add_sqrt`,
  `InformationTheory.sub_sqrt_le_binaryKLLowerInv`, `InformationTheory.le_binaryKLUpperInv_sub`,
  `InformationTheory.le_sub_binaryKLLowerInv`,
  `InformationTheory.min_le_binaryKLUpperInv_sub_binaryKLLowerInv`: Pinsker inverse relaxations
  and variance-dependent width lower bounds.

## References

* Eugenio Clerico, Hamish E Flynn, Patrick Rebeschini, *Uniform mean estimation for monotonic
  processes*, arXiv:2502.01244 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Real Set Topology
open scoped ENNReal unitInterval

namespace InformationTheory

/-! ### Analytic properties of `binaryKL` -/

section BinaryKLAnalytic

private noncomputable def klReal (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

private lemma mem_nhds_prod_mk {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {a : α} {b : β} {s : Set α} {t : Set β} (hs : s ∈ 𝓝 a) (ht : t ∈ 𝓝 b) :
    s ×ˢ t ∈ 𝓝 (a, b) := by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hs ht

private lemma mul_log_div_sub (a b : ℝ) (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0; · simp [ha]
  · rw [Real.log_div ha hb]; ring

private lemma klReal_eq_split {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    klReal p q = (p * Real.log p + (1 - p) * Real.log (1 - p)) -
      p * Real.log q - (1 - p) * Real.log (1 - q) := by
  unfold klReal
  rw [mul_log_div_sub p q hq0.ne', mul_log_div_sub (1 - p) (1 - q) (sub_pos.mpr hq1).ne']; ring

private lemma klReal_nonneg (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : 0 ≤ klReal p q := by
  by_cases hpq : p = q
  · subst hpq; simp [klReal, div_self hq0.ne', div_self (sub_pos.mpr hq1).ne']
  · have hne : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr fun h ↦ hpq (Subtype.ext h)
    have hlt : 0 < ENNReal.ofReal (klReal p q) := by
      rw [show ENNReal.ofReal (klReal p q) = binaryKL p q from
        (binaryKL_of_pos_of_lt_one p hq0 hq1).symm]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * ((p : ℝ) - q) ^ 2))
        (ofReal_two_mul_sq_sub_le_binaryKL p q)
    exact (ENNReal.ofReal_pos.mp hlt).le

private lemma hasDerivAt_klReal_right (p : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (klReal p) ((q - p) / (q * (1 - q))) q := by
  have hg := ((hasDerivAt_const q (p * Real.log p + (1 - p) * Real.log (1 - p))).fun_sub
    ((Real.hasDerivAt_log hq0.ne').const_mul p)).fun_sub
    (((Real.hasDerivAt_log (sub_pos.mpr hq1).ne').comp q
      ((hasDerivAt_id q).const_sub (1 : ℝ))).const_mul (1 - p))
  have hval : 0 - p * q⁻¹ - (1 - p) * ((1 - q)⁻¹ * (-1)) = (q - p) / (q * (1 - q)) := by
    have : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'; field_simp [hq0.ne', this]; ring
  refine (hval ▸ hg).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hq0, hq1⟩] with r hr using klReal_eq_split hr.1 hr.2

private lemma continuousOn_klReal_prod :
    ContinuousOn (Function.uncurry klReal) (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  have h1 : ContinuousOn (fun x : ℝ × ℝ ↦ x.1 * Real.log x.1) S :=
    (Real.continuous_mul_log.comp continuous_fst).continuousOn
  have h2 : ContinuousOn (fun x : ℝ × ℝ ↦ (1 - x.1) * Real.log (1 - x.1)) S :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_fst)).continuousOn
  have h3 : ContinuousOn (fun x : ℝ × ℝ ↦ x.1 * Real.log x.2) S :=
    continuous_fst.continuousOn.mul
      (ContinuousOn.log continuous_snd.continuousOn fun _ hx ↦ hx.2.1.ne')
  have h4 : ContinuousOn (fun x : ℝ × ℝ ↦ (1 - x.1) * Real.log (1 - x.2)) S :=
    (continuous_const.sub continuous_fst).continuousOn.mul (ContinuousOn.log
      (continuous_const.sub continuous_snd).continuousOn fun _ hx ↦ (sub_pos.mpr hx.2.2).ne')
  exact (((h1.add h2).sub h3).sub h4).congr fun _ hx ↦ klReal_eq_split hx.2.1 hx.2.2

private lemma continuous_klReal_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Continuous (fun p : ℝ ↦ klReal p q) :=
  continuousOn_univ.mp <| continuousOn_klReal_prod.comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hq0, hq1⟩

private lemma hasDerivAt_klReal_left {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun r ↦ klReal r q) (Real.log ((p * (1 - q)) / (q * (1 - p)))) p := by
  have hsub : HasDerivAt (fun r ↦ 1 - r) (-1) p := (hasDerivAt_id p).const_sub (1 : ℝ)
  have hg := ((((hasDerivAt_id p).fun_mul (Real.hasDerivAt_log hp0.ne')).fun_add
    (hsub.fun_mul ((Real.hasDerivAt_log (sub_pos.mpr hp1).ne').comp p hsub))).fun_sub
    ((hasDerivAt_id p).mul_const (Real.log q))).fun_sub (hsub.mul_const (Real.log (1 - q)))
  have hval : (1 * Real.log p + p * p⁻¹) +
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) -
      1 * Real.log q - (-1) * Real.log (1 - q) = Real.log ((p * (1 - q)) / (q * (1 - p))) := by
    have hp1' : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    rw [Real.log_div (mul_pos hp0 (sub_pos.mpr hq1)).ne' (mul_pos hq0 (sub_pos.mpr hp1)).ne',
      Real.log_mul hp0.ne' (sub_pos.mpr hq1).ne', Real.log_mul hq0.ne' hp1']
    field_simp [hp0.ne', hp1']; ring
  exact (hval ▸ hg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ klReal_eq_split hq0 hq1)

private lemma symm_lt_symm {a b : unitInterval} (h : a < b) :
    unitInterval.symm b < unitInterval.symm a := by
  change 1 - (b : ℝ) < 1 - (a : ℝ); linarith [show (a : ℝ) < b from h]

private lemma symm_le_symm {a b : unitInterval} (h : a ≤ b) :
    unitInterval.symm b ≤ unitInterval.symm a := by
  change 1 - (b : ℝ) ≤ 1 - (a : ℝ); linarith [show (a : ℝ) ≤ b from h]

/-- In its second argument, `binaryKL p` is strictly decreasing on `[0, p]`. -/
theorem binaryKL_strictAnti_right {p q₁ q₂ : unitInterval} (h12 : q₁ < q₂) (h2p : q₂ ≤ p) :
    binaryKL p q₂ < binaryKL p q₁ := by
  have hq1_lt : (q₁ : ℝ) < q₂ := h12; have hq2_le : (q₂ : ℝ) ≤ p := h2p
  have hp_pos : 0 < (p : ℝ) := (unitInterval.nonneg q₁).trans_lt (hq1_lt.trans_le hq2_le)
  rcases (unitInterval.nonneg q₁).eq_or_lt with hq1_zero | hq1_pos
  · have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp_pos
    rw [show q₁ = 0 from Subtype.ext hq1_zero.symm, binaryKL_zero_right,
      ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim]
    rcases (unitInterval.le_one q₂).eq_or_lt with hq2_one | hq2_lt
    · have hp1 : (p : ℝ) = 1 := le_antisymm (unitInterval.le_one p) (by linarith)
      rw [show p = 1 from Subtype.ext hp1, show q₂ = 1 from Subtype.ext hq2_one, binaryKL_self]
      exact ENNReal.zero_lt_top
    · exact (binaryKL_ne_top_of_pos_of_lt_one p (by linarith) hq2_lt).lt_top
  · rcases (unitInterval.le_one q₂).eq_or_lt with hq2_one | hq2_lt
    · have hp1 : (p : ℝ) = 1 := le_antisymm (unitInterval.le_one p) (by linarith)
      rw [show p = 1 from Subtype.ext hp1, show q₂ = 1 from Subtype.ext hq2_one, binaryKL_self,
        binaryKL_one_left hq1_pos, ENNReal.ofReal_pos]
      linarith [Real.log_neg hq1_pos (lt_of_lt_of_eq hq1_lt hq2_one)]
    · rw [binaryKL_of_pos_of_lt_one p (hq1_pos.trans hq1_lt) hq2_lt,
        binaryKL_of_pos_of_lt_one p hq1_pos (hq1_lt.trans hq2_lt)]
      have hIcc : Set.Icc (q₁ : ℝ) q₂ ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun _ hx ↦ ⟨hq1_pos.trans_le hx.1, hx.2.trans_lt hq2_lt⟩
      have hanti : StrictAntiOn (klReal p) (Set.Icc (q₁ : ℝ) q₂) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((continuousOn_klReal_prod.comp
          (continuous_const.prodMk continuous_id).continuousOn
            fun _ hx ↦ ⟨trivial, hx⟩).mono hIcc) fun x hx ↦ ?_
        rw [interior_Icc] at hx; have hx01 := hIcc ⟨hx.1.le, hx.2.le⟩
        rw [(hasDerivAt_klReal_right p hx01.1 hx01.2).deriv]
        exact div_neg_of_neg_of_pos (sub_neg.mpr (hx.2.trans_le hq2_le))
          (mul_pos hx01.1 (sub_pos.mpr hx01.2))
      have hs := hanti (left_mem_Icc.mpr hq1_lt.le) (right_mem_Icc.mpr hq1_lt.le) hq1_lt
      exact (ENNReal.ofReal_lt_ofReal_iff
        ((klReal_nonneg p (hq1_pos.trans hq1_lt) hq2_lt).trans_lt hs)).mpr hs

/-- In its second argument, `binaryKL p` is strictly increasing on `[p, 1]`. -/
theorem binaryKL_strictMono_right {p q₁ q₂ : unitInterval} (hp1 : p ≤ q₁) (h12 : q₁ < q₂) :
    binaryKL p q₁ < binaryKL p q₂ := by
  rw [← binaryKL_symm p q₁, ← binaryKL_symm p q₂]
  exact binaryKL_strictAnti_right (symm_lt_symm h12) (symm_le_symm hp1)

/-- In its second argument, `binaryKL p` is antitone on `[0, p]`. -/
theorem binaryKL_anti_right_of_le {p q₁ q₂ : unitInterval} (h12 : q₁ ≤ q₂) (h2p : q₂ ≤ p) :
    binaryKL p q₂ ≤ binaryKL p q₁ :=
  h12.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (binaryKL_strictAnti_right h h2p).le

/-- In its second argument, `binaryKL p` is monotone on `[p, 1]`. -/
theorem binaryKL_mono_right_of_le {p q₁ q₂ : unitInterval} (hp1 : p ≤ q₁) (h12 : q₁ ≤ q₂) :
    binaryKL p q₁ ≤ binaryKL p q₂ :=
  h12.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (binaryKL_strictMono_right hp1 h).le

/-- In its first argument, `binaryKL · q` is strictly decreasing on `[0, q]` when `q < 1`. -/
theorem binaryKL_strictAnti_left {p₁ p₂ q : unitInterval} (h12 : p₁ < p₂) (h2q : p₂ ≤ q)
    (hq1 : (q : ℝ) < 1) : binaryKL p₂ q < binaryKL p₁ q := by
  have hp12 : (p₁ : ℝ) < p₂ := h12; have hp2q : (p₂ : ℝ) ≤ q := h2q
  have hq0 : 0 < (q : ℝ) := (unitInterval.nonneg p₁).trans_lt (hp12.trans_le hp2q)
  rw [binaryKL_of_pos_of_lt_one p₁ hq0 hq1, binaryKL_of_pos_of_lt_one p₂ hq0 hq1]
  have hanti : StrictAntiOn (fun r ↦ klReal r q) (Set.Icc (p₁ : ℝ) p₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (continuous_klReal_left hq0 hq1).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; have hx0 : 0 < x := (unitInterval.nonneg p₁).trans_lt hx.1
    have hxq : x < (q : ℝ) := hx.2.trans_le hp2q; have hx1 : x < 1 := hxq.trans hq1
    rw [(hasDerivAt_klReal_left hx0 hx1 hq0 hq1).deriv]
    refine Real.log_neg (div_pos (mul_pos hx0 (sub_pos.mpr hq1))
      (mul_pos hq0 (sub_pos.mpr hx1))) ?_
    rw [div_lt_one (mul_pos hq0 (sub_pos.mpr hx1))]; nlinarith
  have hs := hanti (left_mem_Icc.mpr hp12.le) (right_mem_Icc.mpr hp12.le) hp12
  exact (ENNReal.ofReal_lt_ofReal_iff ((klReal_nonneg p₂ hq0 hq1).trans_lt hs)).mpr hs

/-- In its first argument, `binaryKL · q` is strictly increasing on `[q, 1]` when `0 < q`. -/
theorem binaryKL_strictMono_left {p₁ p₂ q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : q ≤ p₁)
    (h12 : p₁ < p₂) : binaryKL p₁ q < binaryKL p₂ q := by
  rw [← binaryKL_symm p₁ q, ← binaryKL_symm p₂ q]
  exact binaryKL_strictAnti_left (symm_lt_symm h12) (symm_le_symm hq1)
    (by rw [unitInterval.coe_symm_eq]; linarith)

/-- In its first argument, `binaryKL · q` is antitone on `[0, q]`. -/
theorem binaryKL_anti_left_of_le {p₁ p₂ q : unitInterval} (h12 : p₁ ≤ p₂) (h2q : p₂ ≤ q) :
    binaryKL p₂ q ≤ binaryKL p₁ q := by
  rcases h12.eq_or_lt with rfl | hlt; · exact le_rfl
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
    · have hp1_ne : p₁ ≠ 1 := fun h ↦ by
        linarith [show (p₁ : ℝ) < p₂ from hlt, show (p₁ : ℝ) = 1 from congrArg Subtype.val h,
          unitInterval.le_one p₂]
      rw [show q = 1 from Subtype.ext hq1, binaryKL_one_right p₁,
        ite_eq_right_iff.mpr fun h ↦ (hp1_ne h).elim]; exact le_top
    · exact (binaryKL_strictAnti_left hlt h2q hq1).le

/-- In its first argument, `binaryKL · q` is monotone on `[q, 1]`. -/
theorem binaryKL_mono_left_of_le {p₁ p₂ q : unitInterval} (hq1 : q ≤ p₁) (h12 : p₁ ≤ p₂) :
    binaryKL p₁ q ≤ binaryKL p₂ q := by
  rw [← binaryKL_symm p₁ q, ← binaryKL_symm p₂ q]
  exact binaryKL_anti_left_of_le (symm_le_symm h12) (symm_le_symm hq1)

private lemma neg_one_le_mul_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : -1 ≤ x * Real.log x := by
  rcases hx0.eq_or_lt with rfl | hx; · simp
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le
    rw [Real.log_inv] at h
    have : x * (x⁻¹ - 1) = 1 - x := by field_simp [hx.ne']
    linarith

private lemma tendsto_binaryKL_zero_right {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    Tendsto (Function.uncurry binaryKL) (𝓝 (p, (0 : unitInterval))) (𝓝 ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro M
  let C0 : ℝ := 2 + (M : ℝ); let δ : ℝ := min (1 / 2) (Real.exp (-(2 * (C0 + 2) / (p : ℝ))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hp_nhds : {a : unitInterval | (p : ℝ) / 2 < (a : ℝ)} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds (show (p : ℝ) / 2 < p by linarith)
  have hq_nhds : {b : unitInterval | (b : ℝ) < δ} ∈ 𝓝 (0 : unitInterval) :=
    (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds (by simpa using hδ_pos)
  filter_upwards [mem_nhds_prod_mk hp_nhds hq_nhds] with ⟨p', q'⟩ ⟨hp', hq'⟩
  have hp'_gt : (p : ℝ) / 2 < p' := hp'; have hq'_lt : (q' : ℝ) < δ := hq'
  rcases (unitInterval.nonneg q').eq_or_lt with hq0 | hq0
  · have hp'_ne : p' ≠ 0 := fun h ↦ by linarith [show (p' : ℝ) = 0 from congrArg Subtype.val h]
    rw [Function.uncurry_apply_pair, show q' = 0 from Subtype.ext hq0.symm, binaryKL_zero_right,
      ite_eq_right_iff.mpr fun h ↦ (hp'_ne h).elim]; exact ENNReal.coe_lt_top
  · have hq1 : (q' : ℝ) < 1 := hq'_lt.trans (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    rw [Function.uncurry_apply_pair, binaryKL_of_pos_of_lt_one p' hq0 hq1,
      ← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (M : ℝ) < ENNReal.ofReal (klReal p' q'); rw [klReal_eq_split hq0 hq1]
    have he1 := neg_one_le_mul_log (unitInterval.nonneg p') (unitInterval.le_one p')
    have he2 := neg_one_le_mul_log (sub_nonneg.mpr (unitInterval.le_one p'))
      (by linarith [unitInterval.nonneg p'])
    have hlogq : Real.log (q' : ℝ) < -(2 * (C0 + 2) / (p : ℝ)) :=
      (Real.log_lt_iff_lt_exp hq0).mpr (hq'_lt.trans_le (min_le_right _ _))
    have hneg1 : 0 ≤ -(1 - (p' : ℝ)) * Real.log (1 - q') :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [unitInterval.le_one p'])
        (Real.log_nonpos (sub_pos.mpr hq1).le (by linarith [hq0.le]))
    have hpos_r : 0 < 2 * (C0 + 2) / (p : ℝ) := by positivity
    have hmul : (p : ℝ) / 2 * (2 * (C0 + 2) / (p : ℝ)) = C0 + 2 := by field_simp [hp0.ne']
    have hgt : (M : ℝ) < (p' : ℝ) * Real.log p' + (1 - p') * Real.log (1 - p') -
        p' * Real.log q' - (1 - p') * Real.log (1 - q') := by
      have : C0 + 2 < -(p' : ℝ) * Real.log (q' : ℝ) := by nlinarith
      dsimp [C0] at *; linarith
    exact (ENNReal.ofReal_lt_ofReal_iff ((NNReal.coe_nonneg M).trans_lt hgt)).mpr hgt

private lemma continuousAt_binaryKL_interior (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : ContinuousAt (Function.uncurry binaryKL) (p, q) := by
  have hmem : ((p : ℝ), (q : ℝ)) ∈ interior (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [interior_prod_eq, interior_univ, interior_Ioo]; exact ⟨trivial, hq0, hq1⟩
  have hpair : Continuous (fun x : unitInterval × unitInterval ↦ ((x.1 : ℝ), (x.2 : ℝ))) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  have ht : Tendsto (fun x : unitInterval × unitInterval ↦ ENNReal.ofReal (klReal x.1 x.2))
      (𝓝 (p, q)) (𝓝 (ENNReal.ofReal (klReal p q))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuousOn_klReal_prod.continuousAt (mem_interior_iff_mem_nhds.mp hmem)).tendsto.comp
        (hpair.tendsto (p, q)))
  refine ContinuousAt.congr ht ?_
  filter_upwards [mem_nhds_prod_mk Filter.univ_mem
    ((isOpen_Ioo.preimage continuous_subtypeVal).mem_nhds ⟨hq0, hq1⟩)] with x hx
  exact (binaryKL_of_pos_of_lt_one x.1 hx.2.1 hx.2.2).symm

private lemma lowerSemicontinuousAt_binaryKL_zero_right (p : unitInterval) :
    LowerSemicontinuousAt (Function.uncurry binaryKL) (p, (0 : unitInterval)) := by
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0
  · intro y hy; rw [show p = 0 from Subtype.ext hp0.symm] at hy; simp at hy
  · intro y hy; have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp0
    rw [Function.uncurry_apply_pair, binaryKL_zero_right,
      ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim] at hy
    exact (tendsto_binaryKL_zero_right hp0).eventually (isOpen_Ioi.mem_nhds hy)

/-- Joint lower semicontinuity of `binaryKL` on `unitInterval × unitInterval`. -/
theorem lowerSemicontinuous_binaryKL : LowerSemicontinuous (Function.uncurry binaryKL) := by
  intro ⟨p, q⟩
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · exact (show q = 0 from Subtype.ext hq0.symm) ▸ lowerSemicontinuousAt_binaryKL_zero_right p
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
    · rw [show q = 1 from Subtype.ext hq1]
      have hmap : Tendsto (fun x : unitInterval × unitInterval ↦
          (unitInterval.symm x.1, unitInterval.symm x.2)) (𝓝 (p, (1 : unitInterval)))
          (𝓝 (unitInterval.symm p, (0 : unitInterval))) := by
        simpa [unitInterval.symm_one] using
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            (unitInterval.continuous_symm.comp continuous_snd)).tendsto (p, (1 : unitInterval))
      intro y hy
      have hy' : y < Function.uncurry binaryKL (unitInterval.symm p, (0 : unitInterval)) := by
        simpa [Function.uncurry_apply_pair, ← unitInterval.symm_one, binaryKL_symm] using hy
      filter_upwards [hmap.eventually
        (lowerSemicontinuousAt_binaryKL_zero_right (unitInterval.symm p) y hy')] with ⟨a, b⟩ hx
      simpa only [Function.uncurry_apply_pair, binaryKL_symm] using hx
    · exact (continuousAt_binaryKL_interior p hq0 hq1).lowerSemicontinuousAt

private lemma continuousAt_binaryKL_zero_right (p : unitInterval) :
    ContinuousAt (binaryKL p) (0 : unitInterval) := by
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0
  · rw [show p = 0 from Subtype.ext hp0.symm]
    have ht1 : Tendsto (fun r : unitInterval ↦ 1 - (r : ℝ)) (𝓝 0) (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_subtypeVal.continuousAt (x := (0 : unitInterval)))
    have ht : Tendsto (fun r : unitInterval ↦ ENNReal.ofReal (-Real.log (1 - (r : ℝ))))
        (𝓝 (0 : unitInterval)) (𝓝 (ENNReal.ofReal (-Real.log 1))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_log one_ne_zero).neg.tendsto.comp ht1)
    have hcont : ContinuousAt (fun r : unitInterval ↦ ENNReal.ofReal (-Real.log (1 - (r : ℝ))))
        0 := by rw [ContinuousAt]; simpa [Real.log_one] using ht
    refine hcont.congr ?_
    filter_upwards [(isOpen_lt continuous_subtypeVal continuous_const).mem_nhds
      (by norm_num : ((0 : unitInterval) : ℝ) < 1)] with r hr using (binaryKL_zero_left hr).symm
  · have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp0
    change Tendsto (binaryKL p) (𝓝 0) (𝓝 (binaryKL p 0))
    rw [binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim]
    exact (tendsto_binaryKL_zero_right hp0).comp ((continuous_const.prodMk continuous_id).tendsto 0)

/-- For fixed `p : unitInterval`, the map `q ↦ binaryKL p q` is continuous on `unitInterval`. -/
theorem continuous_binaryKL_right (p : unitInterval) :
    Continuous (fun q : unitInterval ↦ binaryKL p q) := by
  rw [continuous_iff_continuousAt]; intro q
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · exact (show q = 0 from Subtype.ext hq0.symm) ▸ continuousAt_binaryKL_zero_right p
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
    · rw [show q = 1 from Subtype.ext hq1, ContinuousAt, ← binaryKL_symm p 1, unitInterval.symm_one]
      rw [show (fun r ↦ binaryKL p r) = fun r ↦ binaryKL (unitInterval.symm p)
        (unitInterval.symm r) from funext fun r ↦ (binaryKL_symm p r).symm]
      exact (continuousAt_binaryKL_zero_right (unitInterval.symm p)).tendsto.comp
        (by simpa [unitInterval.symm_one] using unitInterval.continuous_symm.tendsto 1)
    · exact (continuousAt_binaryKL_interior p hq0 hq1).comp
        (continuous_const.prodMk continuous_id).continuousAt

/-- Sublevel sets of `q ↦ binaryKL p q` are closed in `unitInterval`. -/
theorem isClosed_binaryKL_sublevel (p : unitInterval) (C : ℝ≥0∞) :
    IsClosed {q : unitInterval | binaryKL p q ≤ C} :=
  isClosed_le (continuous_binaryKL_right p) continuous_const

/-- Sublevel sets of `binaryKL p` embedded in `ℝ` are compact. -/
theorem isCompact_binaryKL_sublevel_real (p : unitInterval) (C : ℝ≥0∞) :
    IsCompact {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, binaryKL p ⟨q, hq⟩ ≤ C} := by
  rw [show {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, binaryKL p ⟨q, hq⟩ ≤ C} =
      Subtype.val '' {q : unitInterval | binaryKL p q ≤ C} from Set.ext fun r ↦
    ⟨fun ⟨hr, h⟩ ↦ ⟨⟨r, hr⟩, h, rfl⟩, fun ⟨⟨_, hq⟩, h, hr⟩ ↦ hr ▸ ⟨hq, h⟩⟩]
  exact (isClosed_binaryKL_sublevel p C).isCompact.image continuous_subtypeVal

/-- **Reverse `χ²` quadratic upper bound on `binaryKL`**: for `p : unitInterval` and interior
`q : unitInterval` with `0 < q < 1`, `binaryKL p q ≤ ENNReal.ofReal ((p - q)^2 / (q * (1 - q)))`. -/
theorem binaryKL_le_ofReal_sq_sub_div (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryKL p q ≤ ENNReal.ofReal (((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q))) := by
  have hlog : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → a * Real.log (a / b) ≤ a * (a / b - 1) := by
    intro a b ha hb; rcases ha.eq_or_lt with rfl | ha'; · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha' hb)) ha'.le
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hlog (unitInterval.nonneg p) hq0
  have h2 := hlog (sub_nonneg.mpr (unitInterval.le_one p)) (sub_pos.mpr hq1)
  have halg : (p : ℝ) * ((p : ℝ) / q - 1) + (1 - (p : ℝ)) * ((1 - (p : ℝ)) / (1 - q) - 1) =
      ((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q)) := by
    have : 1 - (q : ℝ) ≠ 0 := (sub_pos.mpr hq1).ne'; field_simp [hq0.ne', this]; ring
  linarith

end BinaryKLAnalytic

/-! ### Upper and lower sublevel inverses of `binaryKL` -/

section BinaryKLInverse

/-- Upper sublevel inverse `sup {q ∈ [0, 1] | binaryKL p q ≤ C}`. -/
noncomputable def binaryKLUpperInv (p : unitInterval) (C : ℝ≥0∞) : ℝ :=
  sSup {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, binaryKL p ⟨q, hq⟩ ≤ C}

/-- Lower sublevel inverse `inf {q ∈ [0, 1] | binaryKL p q ≤ C}`. -/
noncomputable def binaryKLLowerInv (p : unitInterval) (C : ℝ≥0∞) : ℝ :=
  sInf {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, binaryKL p ⟨q, hq⟩ ≤ C}

private abbrev sublevel (p : unitInterval) (C : ℝ≥0∞) : Set ℝ :=
  {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, binaryKL p ⟨q, hq⟩ ≤ C}

/-- Definitional unfolding of `binaryKLUpperInv`. -/
theorem binaryKLUpperInv_def (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLUpperInv p C =
      sSup {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, binaryKL p ⟨q, hq⟩ ≤ C} := rfl

/-- Definitional unfolding of `binaryKLLowerInv`. -/
theorem binaryKLLowerInv_def (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLLowerInv p C =
      sInf {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, binaryKL p ⟨q, hq⟩ ≤ C} := rfl

private lemma sublevel_nonempty (p : unitInterval) (C : ℝ≥0∞) : (sublevel p C).Nonempty :=
  ⟨p, p.property, by rw [Subtype.eta, binaryKL_self]; exact bot_le⟩

private lemma sublevel_bddAbove (p : unitInterval) (C : ℝ≥0∞) : BddAbove (sublevel p C) :=
  ⟨1, fun _ ⟨hq, _⟩ ↦ hq.2⟩

private lemma sublevel_bddBelow (p : unitInterval) (C : ℝ≥0∞) : BddBelow (sublevel p C) :=
  ⟨0, fun _ ⟨hq, _⟩ ↦ hq.1⟩

private lemma binaryKLUpperInv_mem_sublevel (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLUpperInv p C ∈ sublevel p C :=
  (isCompact_binaryKL_sublevel_real p C).sSup_mem (sublevel_nonempty p C)

private lemma binaryKLLowerInv_mem_sublevel (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLLowerInv p C ∈ sublevel p C :=
  (isCompact_binaryKL_sublevel_real p C).sInf_mem (sublevel_nonempty p C)

/-- `binaryKLUpperInv p C` lies in `[0, 1]`. -/
theorem binaryKLUpperInv_mem_Icc (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLUpperInv p C ∈ Set.Icc (0 : ℝ) 1 := (binaryKLUpperInv_mem_sublevel p C).1

/-- `binaryKLLowerInv p C` lies in `[0, 1]`. -/
theorem binaryKLLowerInv_mem_Icc (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLLowerInv p C ∈ Set.Icc (0 : ℝ) 1 := (binaryKLLowerInv_mem_sublevel p C).1

/-- Nonnegativity of `binaryKLUpperInv p C`. -/
theorem binaryKLUpperInv_nonneg (p : unitInterval) (C : ℝ≥0∞) : 0 ≤ binaryKLUpperInv p C :=
  (binaryKLUpperInv_mem_Icc p C).1

/-- Upper bound `binaryKLUpperInv p C ≤ 1`. -/
theorem binaryKLUpperInv_le_one (p : unitInterval) (C : ℝ≥0∞) : binaryKLUpperInv p C ≤ 1 :=
  (binaryKLUpperInv_mem_Icc p C).2

/-- Nonnegativity of `binaryKLLowerInv p C`. -/
theorem binaryKLLowerInv_nonneg (p : unitInterval) (C : ℝ≥0∞) : 0 ≤ binaryKLLowerInv p C :=
  (binaryKLLowerInv_mem_Icc p C).1

/-- Upper bound `binaryKLLowerInv p C ≤ 1`. -/
theorem binaryKLLowerInv_le_one (p : unitInterval) (C : ℝ≥0∞) : binaryKLLowerInv p C ≤ 1 :=
  (binaryKLLowerInv_mem_Icc p C).2

/-- `p ≤ binaryKLUpperInv p C`. -/
theorem le_binaryKLUpperInv (p : unitInterval) (C : ℝ≥0∞) : (p : ℝ) ≤ binaryKLUpperInv p C :=
  le_csSup (sublevel_bddAbove p C) ⟨p.property, by rw [Subtype.eta, binaryKL_self]; exact bot_le⟩

/-- `binaryKLLowerInv p C ≤ p`. -/
theorem binaryKLLowerInv_le (p : unitInterval) (C : ℝ≥0∞) : binaryKLLowerInv p C ≤ (p : ℝ) :=
  csInf_le (sublevel_bddBelow p C) ⟨p.property, by rw [Subtype.eta, binaryKL_self]; exact bot_le⟩

/-- `binaryKLLowerInv p C ≤ binaryKLUpperInv p C`. -/
theorem binaryKLLowerInv_le_binaryKLUpperInv (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLLowerInv p C ≤ binaryKLUpperInv p C :=
  (binaryKLLowerInv_le p C).trans (le_binaryKLUpperInv p C)

/-- Sublevel attainment at `binaryKLUpperInv p C`. -/
theorem binaryKL_binaryKLUpperInv_le (p : unitInterval) (C : ℝ≥0∞) :
    binaryKL p ⟨binaryKLUpperInv p C, binaryKLUpperInv_mem_Icc p C⟩ ≤ C :=
  (binaryKLUpperInv_mem_sublevel p C).2

/-- Sublevel attainment at `binaryKLLowerInv p C`. -/
theorem binaryKL_binaryKLLowerInv_le (p : unitInterval) (C : ℝ≥0∞) :
    binaryKL p ⟨binaryKLLowerInv p C, binaryKLLowerInv_mem_Icc p C⟩ ≤ C :=
  (binaryKLLowerInv_mem_sublevel p C).2

/-- Exact interval characterization:
`binaryKL p q ≤ C ↔ q ∈ [binaryKLLowerInv p C, binaryKLUpperInv p C]`. -/
theorem binaryKL_le_iff_mem_Icc (p q : unitInterval) (C : ℝ≥0∞) :
    binaryKL p q ≤ C ↔ (q : ℝ) ∈ Set.Icc (binaryKLLowerInv p C) (binaryKLUpperInv p C) := by
  refine ⟨fun h ↦ ⟨csInf_le (sublevel_bddBelow p C) ⟨q.property, h⟩,
    le_csSup (sublevel_bddAbove p C) ⟨q.property, h⟩⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  rcases le_total q p with hqp | hpq
  · exact (binaryKL_anti_right_of_le (show (⟨binaryKLLowerInv p C, _⟩ : unitInterval) ≤ q from hlo)
      hqp).trans (binaryKL_binaryKLLowerInv_le p C)
  · exact (binaryKL_mono_right_of_le hpq
      (show q ≤ (⟨binaryKLUpperInv p C, _⟩ : unitInterval) from hhi)).trans
        (binaryKL_binaryKLUpperInv_le p C)

/-- Upper-side equivalence: for `p ≤ q`, `q ≤ binaryKLUpperInv p C ↔ binaryKL p q ≤ C`. -/
theorem le_binaryKLUpperInv_iff {p q : unitInterval} (hpq : p ≤ q) (C : ℝ≥0∞) :
    (q : ℝ) ≤ binaryKLUpperInv p C ↔ binaryKL p q ≤ C := by
  rw [binaryKL_le_iff_mem_Icc]
  exact ⟨fun h ↦ ⟨(binaryKLLowerInv_le p C).trans hpq, h⟩, fun h ↦ h.2⟩

/-- Lower-side equivalence: for `q ≤ p`, `binaryKLLowerInv p C ≤ q ↔ binaryKL p q ≤ C`. -/
theorem binaryKLLowerInv_le_iff {p q : unitInterval} (hqp : q ≤ p) (C : ℝ≥0∞) :
    binaryKLLowerInv p C ≤ (q : ℝ) ↔ binaryKL p q ≤ C := by
  rw [binaryKL_le_iff_mem_Icc]
  exact ⟨fun h ↦ ⟨h, le_trans hqp (le_binaryKLUpperInv p C)⟩, fun h ↦ h.1⟩

/-- Reflection symmetry: `binaryKLLowerInv (unitInterval.symm p) C = 1 - binaryKLUpperInv p C`. -/
theorem binaryKLLowerInv_symm (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLLowerInv (unitInterval.symm p) C = 1 - binaryKLUpperInv p C := by
  have hmem : ∀ r : ℝ, r ∈ sublevel (unitInterval.symm p) C ↔ 1 - r ∈ sublevel p C := fun r ↦ by
    refine ⟨fun ⟨hr, hle⟩ ↦ ?_, fun ⟨hr, hle⟩ ↦ ?_⟩
    · have hr' : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      refine ⟨hr', ?_⟩; have hs : unitInterval.symm ⟨r, hr⟩ = ⟨1 - r, hr'⟩ := Subtype.ext rfl
      rwa [← binaryKL_symm p ⟨1 - r, hr'⟩, ← hs, unitInterval.symm_symm]
    · have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      refine ⟨hr', ?_⟩; have hs : unitInterval.symm ⟨1 - r, hr⟩ = ⟨r, hr'⟩ := Subtype.ext (by simp)
      rwa [← hs, binaryKL_symm]
  refine le_antisymm ?_ (le_csInf (sublevel_nonempty (unitInterval.symm p) C) fun r hr ↦ ?_)
  · refine csInf_le (sublevel_bddBelow (unitInterval.symm p) C) ?_
    rw [hmem, sub_sub_cancel]; exact binaryKLUpperInv_mem_sublevel p C
  · have : 1 - r ≤ binaryKLUpperInv p C := le_csSup (sublevel_bddAbove p C) ((hmem r).mp hr)
    linarith

/-- Reflection symmetry: `binaryKLUpperInv (unitInterval.symm p) C = 1 - binaryKLLowerInv p C`. -/
theorem binaryKLUpperInv_symm (p : unitInterval) (C : ℝ≥0∞) :
    binaryKLUpperInv (unitInterval.symm p) C = 1 - binaryKLLowerInv p C := by
  have h := binaryKLLowerInv_symm (unitInterval.symm p) C
  rw [unitInterval.symm_symm] at h; linarith

/-- At threshold `0`, the upper inverse equals `p`. -/
@[simp, grind =]
theorem binaryKLUpperInv_zero_right (p : unitInterval) : binaryKLUpperInv p 0 = (p : ℝ) := by
  refine le_antisymm ?_ (le_binaryKLUpperInv p 0)
  have h := binaryKL_binaryKLUpperInv_le p 0
  rw [nonpos_iff_eq_zero, binaryKL_eq_zero_iff] at h; exact (congrArg Subtype.val h).symm.le

/-- At threshold `0`, the lower inverse equals `p`. -/
@[simp, grind =]
theorem binaryKLLowerInv_zero_right (p : unitInterval) : binaryKLLowerInv p 0 = (p : ℝ) := by
  have h := binaryKLLowerInv_symm (unitInterval.symm p) 0
  rw [unitInterval.symm_symm, binaryKLUpperInv_zero_right, unitInterval.coe_symm_eq,
    sub_sub_cancel] at h; exact h

/-- At threshold `⊤`, the upper inverse equals `1`. -/
@[simp, grind =]
theorem binaryKLUpperInv_top (p : unitInterval) : binaryKLUpperInv p ⊤ = 1 :=
  le_antisymm (binaryKLUpperInv_le_one p ⊤)
    (le_csSup (sublevel_bddAbove p ⊤) ⟨⟨zero_le_one, le_rfl⟩, le_top⟩)

/-- At threshold `⊤`, the lower inverse equals `0`. -/
@[simp, grind =]
theorem binaryKLLowerInv_top (p : unitInterval) : binaryKLLowerInv p ⊤ = 0 := by
  have h := binaryKLLowerInv_symm (unitInterval.symm p) ⊤
  rw [unitInterval.symm_symm, binaryKLUpperInv_top, sub_self] at h; exact h

/-- At `p = 1`, the upper inverse is identically `1`. -/
@[simp, grind =]
theorem binaryKLUpperInv_one_left (C : ℝ≥0∞) : binaryKLUpperInv 1 C = 1 :=
  le_antisymm (binaryKLUpperInv_le_one 1 C) (le_binaryKLUpperInv 1 C)

/-- At `p = 0`, the lower inverse is identically `0`. -/
@[simp, grind =]
theorem binaryKLLowerInv_zero_left (C : ℝ≥0∞) : binaryKLLowerInv 0 C = 0 :=
  le_antisymm (binaryKLLowerInv_le 0 C) (binaryKLLowerInv_nonneg 0 C)

/-- Whenever `p < 1` and `C ≠ ⊤`, the upper inverse stays strictly below `1`. -/
theorem binaryKLUpperInv_lt_one {p : unitInterval} (hp : (p : ℝ) < 1) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLUpperInv p C < 1 := by
  rcases (binaryKLUpperInv_le_one p C).eq_or_lt with h1 | hlt; swap; · exact hlt
  exfalso; have hle := binaryKL_binaryKLUpperInv_le p C
  have hp_ne : p ≠ 1 := fun h ↦ by simp [h] at hp
  rw [show (⟨binaryKLUpperInv p C, _⟩ : unitInterval) = 1 from Subtype.ext h1,
    binaryKL_one_right, ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim] at hle
  exact hC (top_le_iff.mp hle)

/-- Whenever `0 < p` and `C ≠ ⊤`, the lower inverse stays strictly positive. -/
theorem binaryKLLowerInv_pos {p : unitInterval} (hp : 0 < (p : ℝ)) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    0 < binaryKLLowerInv p C := by
  have h := binaryKLUpperInv_lt_one (p := unitInterval.symm p)
    (by rw [unitInterval.coe_symm_eq]; linarith) hC
  rw [binaryKLUpperInv_symm] at h; linarith

/-- Closed form of the upper inverse at `p = 0` for finite thresholds `C ≠ ⊤`. -/
theorem binaryKLUpperInv_zero_left {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLUpperInv 0 C = 1 - Real.exp (-C.toReal) := by
  have hlt1 : 1 - Real.exp (-C.toReal) < 1 := by linarith [Real.exp_pos (-C.toReal)]
  have hexp1 : Real.exp (-C.toReal) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ENNReal.toReal_nonneg (a := C)))
  have hmem : 1 - Real.exp (-C.toReal) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hlt1.le⟩
  refine le_antisymm ?_ (le_csSup (sublevel_bddAbove 0 C) ⟨hmem, by
    rw [binaryKL_zero_left hlt1]; simp [ENNReal.ofReal_toReal hC]⟩)
  have hu_lt := binaryKLUpperInv_lt_one (p := 0) (by norm_num) hC
  have h := binaryKL_binaryKLUpperInv_le 0 C; rw [binaryKL_zero_left hu_lt] at h
  have hle := (ENNReal.ofReal_le_iff_le_toReal hC).mp h
  have hexp : Real.exp (-C.toReal) ≤ 1 - binaryKLUpperInv 0 C :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (sub_pos.mpr hu_lt))
  linarith

/-- Closed form of the lower inverse at `p = 1` for finite thresholds `C ≠ ⊤`. -/
theorem binaryKLLowerInv_one_left {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLLowerInv 1 C = Real.exp (-C.toReal) := by
  have h := binaryKLLowerInv_symm 0 C
  rw [unitInterval.symm_zero, binaryKLUpperInv_zero_left hC] at h; linarith

/-- Whenever `p < 1`, the binary KL divergence at `binaryKLUpperInv p C` equals `C` exactly. -/
theorem binaryKL_binaryKLUpperInv_eq {p : unitInterval} (hp : (p : ℝ) < 1) (C : ℝ≥0∞) :
    binaryKL p ⟨binaryKLUpperInv p C, binaryKLUpperInv_mem_Icc p C⟩ = C := by
  by_cases hC : C = ⊤
  · subst hC; have hp_ne : p ≠ 1 := fun h ↦ by simp [h] at hp
    rw [show (⟨binaryKLUpperInv p ⊤, _⟩ : unitInterval) = 1 from
      Subtype.ext (binaryKLUpperInv_top p), binaryKL_one_right,
      ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim]
  · refine le_antisymm (binaryKL_binaryKLUpperInv_le p C) ?_
    by_contra hlt; push Not at hlt
    let u : unitInterval := ⟨binaryKLUpperInv p C, binaryKLUpperInv_mem_Icc p C⟩
    have hu1 : (u : ℝ) < 1 := binaryKLUpperInv_lt_one hp hC
    rcases Metric.mem_nhds_iff.mp ((continuous_binaryKL_right p).continuousAt.preimage_mem_nhds
      (isOpen_Iio.mem_nhds hlt)) with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) ((1 - (u : ℝ)) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hr_mem : (u : ℝ) + δ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [unitInterval.nonneg u], by linarith [min_le_right (ε / 2) ((1 - (u : ℝ)) / 2)]⟩
    have hdist : dist (⟨(u : ℝ) + δ, hr_mem⟩ : unitInterval) u < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, show (u : ℝ) + δ - u = δ by ring, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) ((1 - (u : ℝ)) / 2)]
    have hr_le : (u : ℝ) + δ ≤ binaryKLUpperInv p C :=
      le_csSup (sublevel_bddAbove p C) ⟨hr_mem, (hball hdist).le⟩
    linarith [show (u : ℝ) = binaryKLUpperInv p C from rfl]

/-- Whenever `0 < p`, the binary KL divergence at `binaryKLLowerInv p C` equals `C` exactly. -/
theorem binaryKL_binaryKLLowerInv_eq {p : unitInterval} (hp : 0 < (p : ℝ)) (C : ℝ≥0∞) :
    binaryKL p ⟨binaryKLLowerInv p C, binaryKLLowerInv_mem_Icc p C⟩ = C := by
  rw [← binaryKL_symm p, show unitInterval.symm ⟨binaryKLLowerInv p C, _⟩ =
    ⟨binaryKLUpperInv (unitInterval.symm p) C, binaryKLUpperInv_mem_Icc _ C⟩ from
      Subtype.ext (binaryKLUpperInv_symm p C).symm]
  exact binaryKL_binaryKLUpperInv_eq (by rw [unitInterval.coe_symm_eq]; linarith) C

end BinaryKLInverse

/-! ### Monotonicity, continuity, measurability, and right-limits -/

section MonotonicityAndContinuity

/-- `binaryKLUpperInv` is monotone in its first argument `p`. -/
theorem binaryKLUpperInv_mono_left {p₁ p₂ : unitInterval} (hp : p₁ ≤ p₂) (C : ℝ≥0∞) :
    binaryKLUpperInv p₁ C ≤ binaryKLUpperInv p₂ C := by
  let u₁ : unitInterval := ⟨binaryKLUpperInv p₁ C, binaryKLUpperInv_mem_Icc p₁ C⟩
  rcases le_total u₁ p₂ with hle | hle
  · exact le_trans hle (le_binaryKLUpperInv p₂ C)
  · exact le_csSup (sublevel_bddAbove p₂ C)
      ⟨u₁.property, (binaryKL_anti_left_of_le hp hle).trans (binaryKL_binaryKLUpperInv_le p₁ C)⟩

/-- `binaryKLLowerInv` is monotone in its first argument `p`. -/
theorem binaryKLLowerInv_mono_left {p₁ p₂ : unitInterval} (hp : p₁ ≤ p₂) (C : ℝ≥0∞) :
    binaryKLLowerInv p₁ C ≤ binaryKLLowerInv p₂ C := by
  have h := binaryKLUpperInv_mono_left (symm_le_symm hp) C
  rw [binaryKLUpperInv_symm, binaryKLUpperInv_symm] at h; linarith

/-- `binaryKLUpperInv` is monotone in the threshold `C`. -/
theorem binaryKLUpperInv_mono_right (p : unitInterval) {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) :
    binaryKLUpperInv p C₁ ≤ binaryKLUpperInv p C₂ :=
  le_csSup (sublevel_bddAbove p C₂)
    ⟨binaryKLUpperInv_mem_Icc p C₁, (binaryKL_binaryKLUpperInv_le p C₁).trans hC⟩

/-- `binaryKLLowerInv` is antitone in the threshold `C`. -/
theorem binaryKLLowerInv_anti_right (p : unitInterval) {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) :
    binaryKLLowerInv p C₂ ≤ binaryKLLowerInv p C₁ :=
  csInf_le (sublevel_bddBelow p C₂)
    ⟨binaryKLLowerInv_mem_Icc p C₁, (binaryKL_binaryKLLowerInv_le p C₁).trans hC⟩

/-- Whenever `p < 1`, `C ↦ binaryKLUpperInv p C` is strictly increasing on `ℝ≥0∞`. -/
theorem binaryKLUpperInv_strictMono_right {p : unitInterval} (hp : (p : ℝ) < 1)
    {C₁ C₂ : ℝ≥0∞} (hC : C₁ < C₂) : binaryKLUpperInv p C₁ < binaryKLUpperInv p C₂ := by
  refine lt_of_le_of_ne (binaryKLUpperInv_mono_right p hC.le) fun heq ↦ ?_
  have h1 := binaryKL_binaryKLUpperInv_eq hp C₁
  rw [show (⟨binaryKLUpperInv p C₁, _⟩ : unitInterval) =
    ⟨binaryKLUpperInv p C₂, binaryKLUpperInv_mem_Icc p C₂⟩ from Subtype.ext heq] at h1
  exact hC.ne (h1.symm.trans (binaryKL_binaryKLUpperInv_eq hp C₂))

/-- Whenever `0 < p`, `C ↦ binaryKLLowerInv p C` is strictly decreasing on `ℝ≥0∞`. -/
theorem binaryKLLowerInv_strictAnti_right {p : unitInterval} (hp : 0 < (p : ℝ))
    {C₁ C₂ : ℝ≥0∞} (hC : C₁ < C₂) : binaryKLLowerInv p C₂ < binaryKLLowerInv p C₁ := by
  have h := binaryKLUpperInv_strictMono_right (p := unitInterval.symm p)
    (by rw [unitInterval.coe_symm_eq]; linarith) hC
  rw [binaryKLUpperInv_symm, binaryKLUpperInv_symm] at h; linarith

private lemma continuous_binaryKL_left_of_interior {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : Continuous (fun p : unitInterval ↦ binaryKL p q) := by
  rw [show (fun p : unitInterval ↦ binaryKL p q) =
      fun p : unitInterval ↦ ENNReal.ofReal (klReal p q) from
    funext fun p ↦ binaryKL_of_pos_of_lt_one p hq0 hq1]
  exact ENNReal.continuous_ofReal.comp
    ((continuous_klReal_left hq0 hq1).comp continuous_subtypeVal)

/-- Joint continuity of `(p, C) ↦ binaryKLUpperInv p C` on `unitInterval × ℝ≥0∞`. -/
theorem continuous_binaryKLUpperInv : Continuous (Function.uncurry binaryKLUpperInv) := by
  rw [continuous_iff_continuousAt]; intro ⟨p, C⟩; rw [Metric.continuousAt_iff']; intro ε hε
  rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1
  · rw [show p = 1 from Subtype.ext hp1]
    have hp_m : {a : unitInterval | 1 - ε < (a : ℝ)} ∈ 𝓝 (1 : unitInterval) :=
      (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds (by simp [hε])
    filter_upwards [mem_nhds_prod_mk hp_m Filter.univ_mem] with x hx
    have hx1 : 1 - ε < (x.1 : ℝ) := hx.1
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, binaryKLUpperInv_one_left,
      Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_binaryKLUpperInv x.1 x.2], by linarith [binaryKLUpperInv_le_one x.1 x.2]⟩
  · let u : ℝ := binaryKLUpperInv p C
    have hlo : ∀ᶠ x : unitInterval × ℝ≥0∞ in 𝓝 (p, C), u - ε < binaryKLUpperInv x.1 x.2 := by
      by_cases hup : (p : ℝ) < u
      · let qv : ℝ := max (u - ε / 2) (((p : ℝ) + u) / 2)
        have hq_u : qv < u := max_lt (by linarith) (by linarith)
        have hq0 : 0 < qv := (unitInterval.nonneg p).trans_lt
          (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        have hq1 : qv < 1 := hq_u.trans_le (binaryKLUpperInv_le_one p C)
        let q : unitInterval := ⟨qv, hq0.le, hq1.le⟩
        have hkl_lt : binaryKL p q < C := by
          rw [← binaryKL_binaryKLUpperInv_eq hp1 C]
          exact binaryKL_strictMono_right (show (p : ℝ) ≤ q from
            le_trans (by linarith) (le_max_right _ _)) (show (q : ℝ) < u from hq_u)
        rcases exists_between hkl_lt with ⟨M, h1, h2⟩
        have hp_m := (continuous_binaryKL_left_of_interior (q := q) hq0 hq1).continuousAt
          |>.preimage_mem_nhds (isOpen_Iio.mem_nhds h1)
        filter_upwards [mem_nhds_prod_mk hp_m (isOpen_Ioi.mem_nhds h2)] with x ⟨hx1, hx2⟩
        have hq_le : qv ≤ binaryKLUpperInv x.1 x.2 :=
          le_csSup (sublevel_bddAbove x.1 x.2) ⟨q.property, (lt_trans hx1 hx2).le⟩
        linarith [le_max_left (u - ε / 2) (((p : ℝ) + u) / 2)]
      · have heq : u = (p : ℝ) := le_antisymm (not_lt.mp hup) (le_binaryKLUpperInv p C)
        have hp_m : {a : unitInterval | (p : ℝ) - ε < (a : ℝ)} ∈ 𝓝 p :=
          (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds
            (show (p : ℝ) - ε < p by linarith)
        filter_upwards [mem_nhds_prod_mk hp_m Filter.univ_mem] with x hx
        have hx1 : (p : ℝ) - ε < (x.1 : ℝ) := hx.1; linarith [le_binaryKLUpperInv x.1 x.2]
    have hhi : ∀ᶠ x : unitInterval × ℝ≥0∞ in 𝓝 (p, C), binaryKLUpperInv x.1 x.2 < u + ε := by
      by_cases hu1 : u < 1
      · let qv : ℝ := min (u + ε / 2) ((u + 1) / 2)
        have hu_q : u < qv := lt_min (by linarith) (by linarith)
        have hq0 : 0 < qv := (binaryKLUpperInv_nonneg p C).trans_lt hu_q
        have hq1 : qv < 1 := (min_le_right _ _).trans_lt (by linarith)
        let q : unitInterval := ⟨qv, hq0.le, hq1.le⟩
        have hC_lt : C < binaryKL p q := by
          rw [← binaryKL_binaryKLUpperInv_eq hp1 C]
          exact binaryKL_strictMono_right (le_binaryKLUpperInv p C) (show u < (q : ℝ) from hu_q)
        rcases exists_between hC_lt with ⟨M, h1, h2⟩
        have hp_m1 := (continuous_binaryKL_left_of_interior (q := q) hq0 hq1).continuousAt
          |>.preimage_mem_nhds (isOpen_Ioi.mem_nhds h2)
        have hp_m2 := (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds
          ((le_binaryKLUpperInv p C).trans_lt hu_q)
        filter_upwards [mem_nhds_prod_mk (Filter.inter_mem hp_m1 hp_m2) (isOpen_Iio.mem_nhds h1)]
          with x ⟨⟨hx1, hx2⟩, hxC⟩
        have hx1' : M < binaryKL x.1 q := hx1; have hx2' : (x.1 : ℝ) < qv := hx2
        have hnot : ¬ (qv ≤ binaryKLUpperInv x.1 x.2) := fun hle ↦
          not_lt.mpr ((le_binaryKLUpperInv_iff hx2'.le x.2).mp hle) (lt_trans hxC hx1')
        linarith [not_le.mp hnot, min_le_left (u + ε / 2) ((u + 1) / 2)]
      · have heq : u = 1 := le_antisymm (binaryKLUpperInv_le_one p C) (not_lt.mp hu1)
        exact Eventually.of_forall fun x ↦ by linarith [binaryKLUpperInv_le_one x.1 x.2]
    filter_upwards [hlo, hhi] with x hl hu
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Joint continuity of `(p, C) ↦ binaryKLLowerInv p C` on `unitInterval × ℝ≥0∞`. -/
theorem continuous_binaryKLLowerInv : Continuous (Function.uncurry binaryKLLowerInv) := by
  rw [show Function.uncurry binaryKLLowerInv = fun x : unitInterval × ℝ≥0∞ ↦
      1 - Function.uncurry binaryKLUpperInv (unitInterval.symm x.1, x.2) from
    funext fun ⟨p, C⟩ ↦ by simp only [Function.uncurry_apply_pair, binaryKLUpperInv_symm]; ring]
  exact continuous_const.sub (continuous_binaryKLUpperInv.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))

/-- Continuity of `C ↦ binaryKLUpperInv p C` on `ℝ≥0∞`. -/
theorem continuous_binaryKLUpperInv_right (p : unitInterval) : Continuous (binaryKLUpperInv p) :=
  continuous_binaryKLUpperInv.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `C ↦ binaryKLLowerInv p C` on `ℝ≥0∞`. -/
theorem continuous_binaryKLLowerInv_right (p : unitInterval) : Continuous (binaryKLLowerInv p) :=
  continuous_binaryKLLowerInv.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `r ↦ binaryKLUpperInv p (ENNReal.ofReal r)` on `[0, ∞)`. -/
theorem continuousOn_binaryKLUpperInv_ofReal (p : unitInterval) :
    ContinuousOn (fun r : ℝ ↦ binaryKLUpperInv p (ENNReal.ofReal r)) (Set.Ici 0) :=
  ((continuous_binaryKLUpperInv_right p).comp ENNReal.continuous_ofReal).continuousOn

/-- Continuity of `r ↦ binaryKLLowerInv p (ENNReal.ofReal r)` on `[0, ∞)`. -/
theorem continuousOn_binaryKLLowerInv_ofReal (p : unitInterval) :
    ContinuousOn (fun r : ℝ ↦ binaryKLLowerInv p (ENNReal.ofReal r)) (Set.Ici 0) :=
  ((continuous_binaryKLLowerInv_right p).comp ENNReal.continuous_ofReal).continuousOn

/-- Joint Borel measurability of `(p, C) ↦ binaryKLUpperInv p C`. -/
theorem measurable_binaryKLUpperInv : Measurable (Function.uncurry binaryKLUpperInv) :=
  continuous_binaryKLUpperInv.measurable

/-- Joint Borel measurability of `(p, C) ↦ binaryKLLowerInv p C`. -/
theorem measurable_binaryKLLowerInv : Measurable (Function.uncurry binaryKLLowerInv) :=
  continuous_binaryKLLowerInv.measurable

/-- Right-continuity limit of `binaryKLUpperInv p` at `C`. -/
theorem tendsto_binaryKLUpperInv_nhdsGT (p : unitInterval) (C : ℝ≥0∞) :
    Tendsto (binaryKLUpperInv p) (𝓝[>] C) (𝓝 (binaryKLUpperInv p C)) :=
  (continuous_binaryKLUpperInv_right p).continuousWithinAt

/-- Right-continuity limit of `binaryKLLowerInv p` at `C`. -/
theorem tendsto_binaryKLLowerInv_nhdsGT (p : unitInterval) (C : ℝ≥0∞) :
    Tendsto (binaryKLLowerInv p) (𝓝[>] C) (𝓝 (binaryKLLowerInv p C)) :=
  (continuous_binaryKLLowerInv_right p).continuousWithinAt

private lemma tendsto_add_ofReal_inv_nat (C : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦ C + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 C) := by
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [add_zero] using (tendsto_const_nhds (x := C)).add h0

/-- For finite `C ≠ ⊤`, `binaryKLUpperInv p C` is the infimum over `C' > C`. -/
theorem binaryKLUpperInv_eq_sInf_gt (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLUpperInv p C = sInf (binaryKLUpperInv p '' Set.Ioi C) := by
  have hbdd : BddBelow (binaryKLUpperInv p '' Set.Ioi C) :=
    ⟨binaryKLUpperInv p C, fun _ ⟨_, hC', h⟩ ↦ h ▸ binaryKLUpperInv_mono_right p hC'.le⟩
  refine le_antisymm (le_csInf ⟨binaryKLUpperInv p ⊤, ⊤, hC.lt_top, rfl⟩
    fun _ ⟨_, hC', h⟩ ↦ h ▸ binaryKLUpperInv_mono_right p hC'.le) ?_
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((continuous_binaryKLUpperInv_right p).continuousAt.tendsto.comp
      (tendsto_add_ofReal_inv_nat C)) fun _ ↦
    csInf_le hbdd ⟨_, ENNReal.lt_add_right hC (ENNReal.ofReal_pos.mpr (by positivity)).ne', rfl⟩

/-- For finite `C ≠ ⊤`, `binaryKLLowerInv p C` is the supremum over `C' > C`. -/
theorem binaryKLLowerInv_eq_sSup_gt (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLLowerInv p C = sSup (binaryKLLowerInv p '' Set.Ioi C) := by
  have hbdd : BddAbove (binaryKLLowerInv p '' Set.Ioi C) :=
    ⟨binaryKLLowerInv p C, fun _ ⟨_, hC', h⟩ ↦ h ▸ binaryKLLowerInv_anti_right p hC'.le⟩
  refine le_antisymm ?_ (csSup_le ⟨binaryKLLowerInv p ⊤, ⊤, hC.lt_top, rfl⟩
    fun _ ⟨_, hC', h⟩ ↦ h ▸ binaryKLLowerInv_anti_right p hC'.le)
  exact le_of_tendsto_of_tendsto'
    ((continuous_binaryKLLowerInv_right p).continuousAt.tendsto.comp
      (tendsto_add_ofReal_inv_nat C)) tendsto_const_nhds fun _ ↦
    le_csSup hbdd ⟨_, ENNReal.lt_add_right hC (ENNReal.ofReal_pos.mpr (by positivity)).ne', rfl⟩

end MonotonicityAndContinuity

/-! ### Pinsker inverse relaxations and variance-dependent width lower bounds -/

section QuantitativeBounds

private lemma two_mul_sqrt_div_two (x : ℝ) : 2 * Real.sqrt (x / 2) = Real.sqrt (2 * x) := by
  calc 2 * Real.sqrt (x / 2)
      = Real.sqrt (2 ^ 2) * Real.sqrt (x / 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (2 ^ 2 * (x / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 * x) := by congr 1; ring

/-- **Upper Pinsker inverse bound**: for finite `C ≠ ⊤`,
`binaryKLUpperInv p C ≤ p + sqrt (C.toReal / 2)`. -/
theorem binaryKLUpperInv_le_add_sqrt (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLUpperInv p C ≤ (p : ℝ) + Real.sqrt (C.toReal / 2) := by
  let u : unitInterval := ⟨binaryKLUpperInv p C, binaryKLUpperInv_mem_Icc p C⟩
  have hsq : 2 * ((p : ℝ) - u) ^ 2 ≤ C.toReal := (ENNReal.ofReal_le_iff_le_toReal hC).mp
    ((ofReal_two_mul_sq_sub_le_binaryKL p u).trans (binaryKL_binaryKLUpperInv_le p C))
  linarith [(Real.sqrt_sq (sub_nonneg.mpr (le_binaryKLUpperInv p C))).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith : ((u : ℝ) - p) ^ 2 ≤ C.toReal / 2))]

/-- **Lower Pinsker inverse bound**: for finite `C ≠ ⊤`,
`p - sqrt (C.toReal / 2) ≤ binaryKLLowerInv p C`. -/
theorem sub_sqrt_le_binaryKLLowerInv (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    (p : ℝ) - Real.sqrt (C.toReal / 2) ≤ binaryKLLowerInv p C := by
  have h := binaryKLUpperInv_le_add_sqrt (unitInterval.symm p) hC
  rw [binaryKLUpperInv_symm, unitInterval.coe_symm_eq] at h; linarith

/-- Pinsker upper bound on the interval width `binaryKLUpperInv p C - binaryKLLowerInv p C`. -/
theorem binaryKLUpperInv_sub_binaryKLLowerInv_le_sqrt (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLUpperInv p C - binaryKLLowerInv p C ≤ Real.sqrt (2 * C.toReal) := by
  linarith [binaryKLUpperInv_le_add_sqrt p hC, sub_sqrt_le_binaryKLLowerInv p hC,
    two_mul_sqrt_div_two C.toReal]

/-- Variance-dependent lower bound on `binaryKLUpperInv p C - p` via reverse `χ²`. -/
theorem le_binaryKLUpperInv_sub (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    min ((1 - (p : ℝ)) / 2) (Real.sqrt ((p : ℝ) * (1 - p) * C.toReal / 2)) ≤
      binaryKLUpperInv p C - (p : ℝ) := by
  let δ : ℝ := min ((1 - (p : ℝ)) / 2) (Real.sqrt ((p : ℝ) * (1 - p) * C.toReal / 2))
  change δ ≤ binaryKLUpperInv p C - (p : ℝ)
  have hδ0 : 0 ≤ δ := le_min (by linarith [unitInterval.le_one p]) (Real.sqrt_nonneg _)
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0
  · linarith [le_antisymm ((min_le_right _ _).trans (by simp [← hp0])) hδ0, le_binaryKLUpperInv p C]
  · rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1
    · linarith [le_antisymm ((min_le_left _ _).trans (by linarith : (1 - (p : ℝ)) / 2 ≤ 0)) hδ0,
        le_binaryKLUpperInv p C]
    · have hδ_le : δ ≤ (1 - (p : ℝ)) / 2 := min_le_left _ _
      have hq0 : 0 < (p : ℝ) + δ := by linarith
      have hq1 : (p : ℝ) + δ < 1 := by linarith
      let q : unitInterval := ⟨(p : ℝ) + δ, hq0.le, hq1.le⟩
      have hdenom : (p : ℝ) * (1 - p) / 2 ≤ (q : ℝ) * (1 - q) := by
        have : (q : ℝ) = (p : ℝ) + δ := rfl; nlinarith
      have hvar : 0 < (p : ℝ) * (1 - p) / 2 := by
        have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1; positivity
      have hc : 0 ≤ (p : ℝ) * (1 - p) * C.toReal / 2 := by
        have := ENNReal.toReal_nonneg (a := C)
        have : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p); positivity
      have hδ_sq : δ ^ 2 ≤ (p : ℝ) * (1 - p) * C.toReal / 2 :=
        (sq_le_sq' (by linarith [Real.sqrt_nonneg ((p : ℝ) * (1 - p) * C.toReal / 2)])
          (min_le_right _ _)).trans_eq (Real.sq_sqrt hc)
      have hkl_r : ((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q)) ≤ C.toReal := by
        rw [show ((p : ℝ) - q) ^ 2 = δ ^ 2 by change ((p : ℝ) - ((p : ℝ) + δ)) ^ 2 = δ ^ 2; ring,
          div_le_iff₀ (hvar.trans_le hdenom)]
        have := ENNReal.toReal_nonneg (a := C); nlinarith
      have hkl : binaryKL p q ≤ C := (binaryKL_le_ofReal_sq_sub_div p hq0 hq1).trans
        ((ENNReal.ofReal_le_ofReal hkl_r).trans_eq (ENNReal.ofReal_toReal hC))
      linarith [show (p : ℝ) + δ ≤ binaryKLUpperInv p C from
        le_csSup (sublevel_bddAbove p C) ⟨q.property, hkl⟩]

/-- Variance-dependent lower bound on `p - binaryKLLowerInv p C`. -/
theorem le_sub_binaryKLLowerInv (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    min ((p : ℝ) / 2) (Real.sqrt ((p : ℝ) * (1 - p) * C.toReal / 2)) ≤
      (p : ℝ) - binaryKLLowerInv p C := by
  have h := le_binaryKLUpperInv_sub (unitInterval.symm p) hC
  rw [binaryKLUpperInv_symm, unitInterval.coe_symm_eq,
    show 1 - (1 - (p : ℝ)) = (p : ℝ) by ring,
    show (1 - (p : ℝ)) * (p : ℝ) = (p : ℝ) * (1 - p) by ring] at h
  linarith

/-- Variance-dependent lower bound on the total interval width
`binaryKLUpperInv p C - binaryKLLowerInv p C` for any `p : unitInterval` and `C ≠ ⊤`. -/
theorem min_le_binaryKLUpperInv_sub_binaryKLLowerInv (p : unitInterval) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    min (min (p : ℝ) (1 - p)) (Real.sqrt (2 * (p : ℝ) * (1 - p) * C.toReal)) ≤
      binaryKLUpperInv p C - binaryKLLowerInv p C := by
  have h1 := min_le_min_right (Real.sqrt ((p : ℝ) * (1 - p) * C.toReal / 2))
    (div_le_div_of_nonneg_right (min_le_right (p : ℝ) (1 - p)) (by norm_num : (0 : ℝ) ≤ 2))
  have h2 := min_le_min_right (Real.sqrt ((p : ℝ) * (1 - p) * C.toReal / 2))
    (div_le_div_of_nonneg_right (min_le_left (p : ℝ) (1 - p)) (by norm_num : (0 : ℝ) ≤ 2))
  have htwo : 2 * min (min (p : ℝ) (1 - p) / 2) (Real.sqrt ((p : ℝ) * (1 - p) * C.toReal / 2)) =
      min (min (p : ℝ) (1 - p)) (Real.sqrt (2 * (p : ℝ) * (1 - p) * C.toReal)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      two_mul_sqrt_div_two ((p : ℝ) * (1 - p) * C.toReal)]
    congr 1; · ring
    · congr 1; ring
  linarith [le_binaryKLUpperInv_sub p hC, le_sub_binaryKLLowerInv p hC]

end QuantitativeBounds

/-! ### Explicit evaluations and non-vacuity witnesses -/

section Witnesses

/-- Explicit boundary evaluation `binaryKLUpperInv 0 (ENNReal.ofReal (Real.log 2)) = 1 / 2`. -/
theorem binaryKLUpperInv_zero_log_two :
    binaryKLUpperInv 0 (ENNReal.ofReal (Real.log 2)) = 1 / 2 := by
  rw [binaryKLUpperInv_zero_left ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- Explicit boundary evaluation `binaryKLLowerInv 1 (ENNReal.ofReal (Real.log 2)) = 1 / 2`. -/
theorem binaryKLLowerInv_one_log_two :
    binaryKLLowerInv 1 (ENNReal.ofReal (Real.log 2)) = 1 / 2 := by
  rw [binaryKLLowerInv_one_left ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- Nontrivial positive and negative witnesses on `unitInterval`: at `p = 1 / 2` and
`C = ENNReal.ofReal (Real.log 2)`, `binaryKL p 0 = ∞` (strictly outside the sublevel interval),
the upper/lower inverses lie strictly in `(0, 1)` with positive width, and
`binaryKLUpperInv 0 C = 1 / 2`. -/
theorem exists_binaryKLInverse_nontrivial_witness :
    ∃ (p : unitInterval) (C : ℝ≥0∞),
      C ≠ ⊤ ∧ binaryKL p 0 = ∞ ∧ ¬ binaryKL p 0 ≤ C ∧ binaryKL 0 p = C ∧
      binaryKLUpperInv 0 C = (p : ℝ) ∧ 0 < binaryKLLowerInv p C ∧
      binaryKLLowerInv p C < binaryKLUpperInv p C ∧ binaryKLUpperInv p C < 1 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩; let C : ℝ≥0∞ := ENNReal.ofReal (Real.log 2)
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_ne0 : p ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p] at this
  have hinf : binaryKL p 0 = ∞ := by
    rw [binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ (hp_ne0 h).elim]
  have hkl0 : binaryKL 0 p = C := by
    rw [binaryKL_zero_left (by norm_num [p] : (p : ℝ) < 1)]
    change ENNReal.ofReal (-Real.log (1 - (1 / 2 : ℝ))) = ENNReal.ofReal (Real.log 2)
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hwidth : 0 < binaryKLUpperInv p C - binaryKLLowerInv p C := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < min (min (p : ℝ) (1 - p)) (Real.sqrt (2 * (p : ℝ) * (1 - p) * C.toReal)) := by
      refine lt_min (lt_min (by norm_num [p]) (by norm_num [p])) ?_
      rw [Real.sqrt_pos, ENNReal.toReal_ofReal hlog.le, show (p : ℝ) = 1 / 2 from rfl]; linarith
    linarith [min_le_binaryKLUpperInv_sub_binaryKLLowerInv p hC]
  exact ⟨p, C, hC, hinf, by rw [hinf]; exact fun h ↦ hC (top_le_iff.mp h), hkl0,
    binaryKLUpperInv_zero_log_two, binaryKLLowerInv_pos (by norm_num [p]) hC, by linarith,
    binaryKLUpperInv_lt_one (by norm_num [p]) hC⟩

end Witnesses

end InformationTheory
