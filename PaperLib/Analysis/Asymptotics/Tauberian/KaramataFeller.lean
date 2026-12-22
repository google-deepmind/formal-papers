module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import PaperLib.Analysis.Asymptotics.Tauberian.PolynomialSqueeze
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Karamata–Feller Tauberian and Monotone Density Theorems

Building on `RegularVariation`, `Abelian`, `HardyLittlewood`, and `PolynomialSqueeze`, this module
establishes measurable slowly varying replacement, the Landau–Karamata Monotone Density Theorems
at $+\infty$ and $0^+$, the dual-regime Karamata Abelian and Hardy–Littlewood–Karamata Tauberian
theorems ($s \to +\infty$, $t \to 0^+$), and the full Karamata–Feller Tauberian equivalences for
monotone functions on $(0, \infty)$ together with power-law and oscillatory sharpness witnesses.

## Main declarations

- `Asymptotics.IsSlowlyVarying.exists_measurable_isEquivalent`,
  `Asymptotics.IsSlowlyVarying.exists_measurable_isEquivalent_of_aemeasurable`
- `Asymptotics.IsSlowlyVarying.isEquivalent_of_isEquivalent_integral_of_monotoneOn`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_of_isEquivalent_integral_of_antitoneOn`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_of_isEquivalent_integral_of_monotoneOn_or_antitoneOn`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_nhdsGT_zero_of_isEquivalent_integral`
- `Asymptotics.IsSlowlyVarying.isEquivalent_laplace_atTop_of_nhdsGT_zero`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_integral_nhdsGT_zero_of_laplace_atTop`
- `Asymptotics.karamata_feller_atTop_iff_nhdsGT_zero`,
  `Asymptotics.karamata_feller_nhdsGT_zero_iff_atTop`
- `Asymptotics.isEquivalent_laplace_rpow_div_gamma_atTop_and_nhdsGT_zero`,
  `Asymptotics.exists_nonneg_laplace_isEquivalent_not_isEquivalent_atTop`

## References

* Francisco Alegría, Juan C. Pozo, *Non-local in time telegraph equations and very slowly
  growing variances*, arXiv:2101.07323 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Polynomial
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Measurable Slowly Varying Replacement -/

/-- If $L$ is slowly varying at $+\infty$ and $g$ is Borel measurable with
$g(x) \sim x^\alpha L(x)$ as $x \to +\infty$, then there exists a Borel measurable slowly varying
function $L'$ satisfying $L'(x) \sim L(x)$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.exists_measurable_isEquivalent {L g : ℝ → ℝ} {α : ℝ}
    (hL : IsSlowlyVarying L) (hg_meas : Measurable g)
    (hg : g ~[atTop] (fun x ↦ x ^ α * L x)) :
    ∃ L' : ℝ → ℝ, Measurable L' ∧ IsSlowlyVarying L' ∧ L' ~[atTop] L := by
  let L' : ℝ → ℝ := fun x ↦ if 0 < x ∧ 0 < g x then x ^ (-α) * g x else 1
  have hL'_meas : Measurable L' :=
    Measurable.ite (measurableSet_Ioi.inter (hg_meas measurableSet_Ioi))
      ((measurable_id.pow_const (-α)).mul hg_meas) measurable_const
  have h_lhs : L' =ᶠ[atTop] fun x ↦ x ^ (-α) * g x :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((hL.rpow_mul α).of_isEquivalent hg).eventually_pos).mono fun _ hx ↦ ite_eq_left hx
  have h_rhs : (fun x : ℝ ↦ x ^ (-α) * (x ^ α * L x)) =ᶠ[atTop] L :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
  have hL'_eq : L' ~[atTop] L := h_lhs.isEquivalent.trans
    (((IsEquivalent.refl (u := fun x : ℝ ↦ x ^ (-α))).mul hg).trans h_rhs.isEquivalent)
  exact ⟨L', hL'_meas, hL.of_isEquivalent hL'_eq, hL'_eq⟩

private lemma measurable_indicator_Ioi_of_monotoneOn_or_antitoneOn {w : ℝ → ℝ}
    (hw : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0)) :
    Measurable ((Ioi (0 : ℝ)).indicator w) := by
  have hm : Measurable (fun x : ℝ ↦ w (Real.exp x)) := hw.elim
    (fun h ↦ Monotone.measurable fun a b hab ↦
      h (Real.exp_pos a) (Real.exp_pos b) (Real.exp_monotone hab))
    (fun h ↦ Antitone.measurable fun a b hab ↦
      h (Real.exp_pos a) (Real.exp_pos b) (Real.exp_monotone hab))
  have heq : (Ioi (0 : ℝ)).indicator w =
      fun t : ℝ ↦ if t ∈ Ioi (0 : ℝ) then w (Real.exp (Real.log t)) else 0 := by
    ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, ite_eq_left ht, Real.exp_log ht]
    · rw [indicator_of_notMem ht, ite_eq_right ht]
  exact heq ▸ Measurable.ite measurableSet_Ioi (hm.comp Real.measurable_log) measurable_const

private lemma measurable_ite_of_continuousOn_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ioi a)) : Measurable (fun x ↦ if a < x then f x else 1) := by
  have hg : Continuous (fun y : ℝ ↦ f (a + Real.exp y)) :=
    hf.comp_continuous (continuous_const.add Real.continuous_exp) fun y ↦
      mem_Ioi.mpr (by linarith [Real.exp_pos y])
  have heq : (fun x ↦ if a < x then f x else 1) =
      fun x ↦ if x ∈ Ioi a then f (a + Real.exp (Real.log (x - a))) else 1 := by
    ext x; by_cases hx : x ∈ Ioi a
    · have hxa : a < x := hx
      rw [ite_eq_left hxa, ite_eq_left hx, Real.exp_log (sub_pos.mpr hxa), add_sub_cancel]
    · have hxa : ¬ a < x := hx; rw [ite_eq_right hxa, ite_eq_right hx]
  exact heq ▸ Measurable.ite measurableSet_Ioi
    (hg.measurable.comp (Real.measurable_log.comp (measurable_id.sub measurable_const)))
    measurable_const

private lemma tendstoUniformlyOn_div_of_aemeasurable {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hL_ae : AEMeasurable L (volume.restrict (Ioi 1))) :
    TendstoUniformlyOn (fun x c ↦ L (c * x) / L x) (fun _ ↦ 1) atTop (Icc 1 2) := by
  let L₀ : ℝ → ℝ := hL_ae.mk L; have hL₀_meas : Measurable L₀ := hL_ae.measurable_mk
  have h_null : volume ({x : ℝ | 1 < x ∧ L x ≠ L₀ x}) = 0 := by
    refine measure_mono_null ?_
      (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hL_ae.ae_eq_mk))
    exact fun _ hx h ↦ hx.2 (h hx.1)
  have h_scale_null : ∀ r > (1 : ℝ), volume ({z : ℝ | 1 ≤ z ∧ L (z * r) ≠ L₀ (z * r)}) = 0 := by
    intro r hr; refine measure_mono_null (t := (fun z ↦ z * r) ⁻¹' {x : ℝ | 1 < x ∧ L x ≠ L₀ x})
      (fun z hz ↦ ⟨by nlinarith [hz.1], hz.2⟩) ?_
    rw [Real.volume_preimage_mul_right (by linarith : r ≠ 0), h_null, mul_zero]
  by_contra h_not; rw [Metric.tendstoUniformlyOn_iff] at h_not; push Not at h_not
  obtain ⟨ε, hε, h_bad⟩ := h_not; obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hL.1
  have h_seq : ∀ n : ℕ, ∃ p : ℝ × ℝ, max 2 (max X₀ (n : ℝ)) ≤ p.1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      ε ≤ |L (p.2 * p.1) / L p.1 - 1| := fun n ↦ by
    obtain ⟨x, hx, c, hc, hd⟩ := Filter.frequently_atTop.mp h_bad (max 2 (max X₀ (n : ℝ)))
    exact ⟨(x, c), hx, hc, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩
  choose p hp_ge hp_mem hp_dist using h_seq
  let x : ℕ → ℝ := fun n ↦ (p n).1; let c : ℕ → ℝ := fun n ↦ (p n).2
  have hx_gt1 : ∀ n, 1 < x n := fun n ↦ by linarith [(le_max_left 2 _).trans (hp_ge n)]
  have hcx_gt1 : ∀ n, 1 < c n * x n := fun n ↦ by nlinarith [hx_gt1 n, (hp_mem n).1]
  have hx_top : Tendsto x atTop atTop := tendsto_atTop_mono
    (fun n ↦ ((le_max_right _ _).trans (le_max_right _ _)).trans (hp_ge n))
    tendsto_natCast_atTop_atTop
  have hcx_top : Tendsto (fun n ↦ c n * x n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by nlinarith [zero_lt_one.trans (hx_gt1 n), (hp_mem n).1]) hx_top
  let B₁ : Set ℝ := ⋃ n : ℕ, {y : ℝ | 1 ≤ y ∧ L (y * x n) ≠ L₀ (y * x n)}
  let B₂ : Set ℝ := ⋃ n : ℕ, {z : ℝ | 1 ≤ z ∧ L (z * (c n * x n)) ≠ L₀ (z * (c n * x n))}
  have hB₁_ae : ∀ᵐ y ∂volume, y ∉ B₁ :=
    compl_mem_ae_iff.mpr (measure_iUnion_null fun n ↦ h_scale_null (x n) (hx_gt1 n))
  have hB₂_ae : ∀ᵐ z ∂volume, z ∉ B₂ :=
    compl_mem_ae_iff.mpr (measure_iUnion_null fun n ↦ h_scale_null _ (hcx_gt1 n))
  have hδ : (0 : ENNReal) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  have h_sm : ∀ r : ℝ, StronglyMeasurable (fun y ↦ L₀ (y * r) / L r) := fun r ↦
    ((hL₀_meas.comp (measurable_id.mul measurable_const)).div_const _).stronglyMeasurable
  obtain ⟨t₁, _, _, ht₁_le, ht₁_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (f := fun n y ↦ L₀ (y * x n) / L (x n)) (g := fun _ ↦ 1) (fun n ↦ h_sm (x n))
    stronglyMeasurable_const (s := Icc (1 : ℝ) 4) measurableSet_Icc measure_Icc_lt_top.ne
    (hB₁_ae.mono fun y hyB hyI ↦ ((hL.tendsto_div (zero_lt_one.trans_le hyI.1)).comp hx_top).congr
      fun n ↦ by
        dsimp only [Function.comp_apply]; rw [show L (y * x n) = L₀ (y * x n) by
          by_contra hne; exact hyB (mem_iUnion.mpr ⟨n, hyI.1, hne⟩)]) hδ
  obtain ⟨t₂, _, _, ht₂_le, ht₂_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (f := fun n z ↦ L₀ (z * (c n * x n)) / L (c n * x n)) (g := fun _ ↦ 1)
    (fun n ↦ h_sm (c n * x n)) stronglyMeasurable_const (s := Icc (1 : ℝ) 2) measurableSet_Icc
    measure_Icc_lt_top.ne (hB₂_ae.mono fun z hzB hzI ↦
      ((hL.tendsto_div (zero_lt_one.trans_le hzI.1)).comp hcx_top).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [show L (z * (c n * x n)) = L₀ (z * (c n * x n)) by
          by_contra hne; exact hzB (mem_iUnion.mpr ⟨n, hzI.1, hne⟩)]) hδ
  let η : ℝ := min (1 / 2) (ε / 4); have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht₁_unif η hη)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht₂_unif η hη)
  let n : ℕ := max N₁ N₂; let F : Set ℝ := (Icc (1 : ℝ) 2 \ t₂) \ B₂
  let K : Set ℝ := (fun z ↦ z * c n) '' F
  have hF_vol : ENNReal.ofReal (3 / 4) ≤ volume F := by
    have h_u : Icc (1 : ℝ) 2 ⊆ F ∪ (t₂ ∪ B₂) := fun z hz ↦ (em (z ∈ t₂ ∪ B₂)).elim Or.inr
      fun h ↦ Or.inl ⟨⟨hz, fun ht ↦ h (Or.inl ht)⟩, fun hb ↦ h (Or.inr hb)⟩
    have h1 : ENNReal.ofReal 1 ≤ volume F + volume t₂ := by
      calc ENNReal.ofReal 1 = volume (Icc (1 : ℝ) 2) := by norm_num [Real.volume_Icc]
        _ ≤ volume F + (volume t₂ + volume B₂) := (measure_mono h_u).trans
            ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
        _ = volume F + volume t₂ := by rw [compl_mem_ae_iff.mp hB₂_ae, add_zero]
    have h34 : ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (h34.trans_le (h1.trans (add_le_add_right ht₂_le _)))
  have hK_vol : volume F ≤ volume K := by
    have hc_pos : 0 < c n := zero_lt_one.trans_le (hp_mem n).1
    have hpre : K = (fun w ↦ w * (c n)⁻¹) ⁻¹' F := by
      ext y; simp only [K, mem_image, mem_preimage]
      exact ⟨fun ⟨w, hw, hwy⟩ ↦ by rw [← hwy, mul_inv_cancel_right₀ hc_pos.ne']; exact hw,
        fun hy ↦ ⟨y * (c n)⁻¹, hy, inv_mul_cancel_right₀ hc_pos.ne' y⟩⟩
    rw [hpre, Real.volume_preimage_mul_right (inv_ne_zero hc_pos.ne') F, inv_inv,
      abs_of_pos hc_pos]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (ENNReal.one_le_ofReal.mpr (hp_mem n).1) zero_le
  have hK_sub : K ⊆ Icc (1 : ℝ) 4 := by
    rintro _ ⟨z, ⟨⟨hz1, _⟩, _⟩, rfl⟩
    exact ⟨by nlinarith [hz1.1, (hp_mem n).1], by nlinarith [hz1.2, (hp_mem n).2, hz1.1]⟩
  have hKE : (K ∩ ((Icc (1 : ℝ) 4 \ t₁) \ B₁)).Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
    have hK_bad : K ⊆ t₁ ∪ B₁ := fun y hyK ↦ by
      by_contra hy_not
      exact h_emp.subset ⟨hyK, ⟨hK_sub hyK, fun h ↦ hy_not (Or.inl h)⟩, fun h ↦ hy_not (Or.inr h)⟩
    have h_le : ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (1 / 4) := hF_vol.trans (hK_vol.trans
      ((measure_mono hK_bad).trans ((measure_union_le _ _).trans
        (by rw [compl_mem_ae_iff.mp hB₁_ae, add_zero]; exact ht₁_le))))
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h_le; norm_num at h_real
  obtain ⟨_, ⟨z, ⟨hz_t₂, hz_B₂⟩, rfl⟩, ⟨hy_t₁, hy_B₁⟩⟩ := hKE
  have hd₁ : |L (z * (c n * x n)) / L (x n) - 1| < η := by
    have h_eq : L ((z * c n) * x n) = L₀ ((z * c n) * x n) := by
      by_contra hne; exact hy_B₁ (mem_iUnion.mpr ⟨n, hy_t₁.1.1, hne⟩)
    rw [← mul_assoc]
    simpa [Real.dist_eq, abs_sub_comm, h_eq] using hN₁ n (le_max_left _ _) (z * c n) hy_t₁
  have hd₂ : |L (z * (c n * x n)) / L (c n * x n) - 1| < η := by
    have h_eq : L (z * (c n * x n)) = L₀ (z * (c n * x n)) := by
      by_contra hne; exact hz_B₂ (mem_iUnion.mpr ⟨n, hz_t₂.1.1, hne⟩)
    simpa [Real.dist_eq, abs_sub_comm, h_eq] using hN₂ n (le_max_right _ _) z hz_t₂
  let A : ℝ := L (z * (c n * x n)) / L (x n); let B : ℝ := L (z * (c n * x n)) / L (c n * x n)
  have hx_X₀ : X₀ ≤ x n := ((le_max_left _ _).trans (le_max_right _ _)).trans (hp_ge n)
  have hx_pos : 0 < x n := zero_lt_one.trans (hx_gt1 n)
  have hcx_pos : 0 < c n * x n := zero_lt_one.trans (hcx_gt1 n)
  have hLx_pos : 0 < L (x n) := hX₀ (x n) hx_X₀
  have hLcx_pos : 0 < L (c n * x n) :=
    hX₀ (c n * x n) (hx_X₀.trans (le_mul_of_one_le_left hx_pos.le (hp_mem n).1))
  have hLz_pos : 0 < L (z * (c n * x n)) := hX₀ (z * (c n * x n))
    ((hx_X₀.trans (le_mul_of_one_le_left hx_pos.le (hp_mem n).1)).trans
      (le_mul_of_one_le_left hcx_pos.le hz_t₂.1.1))
  have hB_ge : 1 / 2 ≤ B := by linarith [(abs_lt.mp hd₂).1, show η ≤ 1 / 2 from min_le_left _ _]
  have hB_pos : 0 < B := by linarith
  have h_quot : L (c n * x n) / L (x n) - 1 = ((A - 1) - (B - 1)) / B := by
    dsimp only [A, B]
    have hLz' : L (c n * x n * z) ≠ 0 := by rw [mul_comm (c n * x n) z]; exact hLz_pos.ne'
    field_simp [hLx_pos.ne', hLcx_pos.ne', hLz_pos.ne', hLz']; ring
  have h_err : |L (c n * x n) / L (x n) - 1| < ε := by
    rw [h_quot, abs_div, abs_of_pos hB_pos, div_lt_iff₀ hB_pos]
    nlinarith [(abs_sub (A - 1) (B - 1)).trans_lt (by linarith : |A - 1| + |B - 1| < 2 * η),
      show η ≤ ε / 4 from min_le_right _ _]
  exact lt_irrefl ε ((hp_dist n).trans_lt h_err)

/-- If $L$ is slowly varying at $+\infty$ and $g$ is almost everywhere measurable on $(1, \infty)$
with $g(x) \sim x^\alpha L(x)$ as $x \to +\infty$, then there exists a Borel measurable slowly
varying function $L'$ satisfying $L'(x) \sim L(x)$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.exists_measurable_isEquivalent_of_aemeasurable {L g : ℝ → ℝ} {α : ℝ}
    (hL : IsSlowlyVarying L) (hg_ae : AEMeasurable g (volume.restrict (Ioi 1)))
    (hg : g ~[atTop] (fun x ↦ x ^ α * L x)) :
    ∃ L' : ℝ → ℝ, Measurable L' ∧ IsSlowlyVarying L' ∧ L' ~[atTop] L := by
  let L₁ : ℝ → ℝ := fun x ↦ x ^ (-α) * g x
  have h_ev_rhs : (fun x : ℝ ↦ x ^ (-α) * (x ^ α * L x)) =ᶠ[atTop] L :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
  have hL₁_eq : L₁ ~[atTop] L :=
    ((IsEquivalent.refl (u := fun x : ℝ ↦ x ^ (-α))).mul hg).trans h_ev_rhs.isEquivalent
  have hL₁ : IsSlowlyVarying L₁ := hL.of_isEquivalent hL₁_eq
  have hL₁_ae : AEMeasurable L₁ (volume.restrict (Ioi 1)) :=
    (measurable_id.pow_const (-α)).aemeasurable.mul hg_ae
  let L₀ : ℝ → ℝ := hL₁_ae.mk L₁; have hL₀_meas : Measurable L₀ := hL₁_ae.measurable_mk
  have h_unif := tendstoUniformlyOn_div_of_aemeasurable hL₁ hL₁_ae
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp <|
    hL₁.1.and (Metric.tendstoUniformlyOn_iff.mp h_unif 1 zero_lt_one)
  let T₀ : ℝ := max 2 X₁; have hT₀_pos : 0 < T₀ := by linarith [le_max_left 2 X₁]
  have hL₀_loc : LocallyIntegrableOn L₀ (Ici T₀) volume := by
    refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K hK_sub hK ↦ ?_
    obtain ⟨B, hB⟩ := hK.bddAbove
    have h_step : ∀ k : ℕ, IntegrableOn L₀ (Ioc (2 ^ k * T₀) (2 ^ (k + 1) * T₀)) volume :=
      fun k ↦ by
        let a : ℝ := 2 ^ k * T₀; have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have ha_ge : T₀ ≤ a := by dsimp only [a]; nlinarith
        have ha0 : 0 < a := by linarith [le_max_left 2 X₁]
        obtain ⟨hLa_pos, hLa_unif⟩ := hX₁ a ((le_max_right _ _).trans ha_ge)
        refine (integrableOn_const (C := 2 * L₁ a) (hs := measure_Ioc_lt_top.ne)).mono'
          hL₀_meas.aestronglyMeasurable ?_
        rw [show 2 ^ (k + 1) * T₀ = 2 * a by dsimp only [a]; ring]
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset
            (fun t ht ↦ show 1 < t by linarith [ht.1, le_max_left 2 X₁])
            hL₁_ae.ae_eq_mk] with t ht ht_eq
        change L₁ t = L₀ t at ht_eq; rw [← ht_eq, Real.norm_eq_abs]
        have hd := hLa_unif (t / a) ⟨(one_le_div ha0).mpr ht.1.le,
          (div_le_iff₀ ha0).mpr (by linarith [ht.2])⟩
        rw [div_mul_cancel₀ _ ha0.ne', Real.dist_eq, abs_sub_comm] at hd
        rw [abs_of_pos ((div_pos_iff_of_pos_right hLa_pos).mp (by linarith [(abs_lt.mp hd).1]))]
        exact ((div_lt_iff₀ hLa_pos).mp (by linarith [(abs_lt.mp hd).2])).le
    have h_dyadic : ∀ m : ℕ, IntegrableOn L₀ (Ioc T₀ (2 ^ m * T₀)) volume := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        rw [← Ioc_union_Ioc_eq_Ioc (by nlinarith : T₀ ≤ 2 ^ k * T₀)
          (by nlinarith : 2 ^ k * T₀ ≤ 2 ^ (k + 1) * T₀)]
        exact ih.union (h_step k)
    obtain ⟨N, hN⟩ := exists_nat_gt (max T₀ B / T₀)
    have h2N : max T₀ B ≤ 2 ^ N * T₀ := (div_le_iff₀ hT₀_pos).mp
      (hN.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le))
    have h_pt : IntegrableOn L₀ {T₀} volume := by
      rw [IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
      exact integrable_zero_measure
    exact (h_pt.union (h_dyadic N)).mono_set fun x hx ↦ (hK_sub hx).eq_or_lt.imp (·.symm)
      fun hx_gt ↦ ⟨hx_gt, ((hB hx).trans (le_max_right _ _)).trans h2N⟩
  have hint_L₀ : ∀ {a b : ℝ}, T₀ ≤ a → a ≤ b → IntervalIntegrable L₀ volume a b := fun ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hL₀_loc.integrableOn_compact_subset (fun _ ht ↦ ha.trans ht.1) isCompact_Icc)
  let G : ℝ → ℝ := fun x ↦ if T₀ ≤ x then x⁻¹ * ∫ t in x..(2 * x), L₀ t else 1
  have hG_cont : ContinuousOn (fun x : ℝ ↦ x⁻¹ * ∫ t in x..(2 * x), L₀ t) (Ici T₀) := by
    refine (continuousOn_id.inv₀ fun x hx ↦ by
      dsimp only [id_eq]; linarith [le_max_left 2 X₁, mem_Ici.mp hx]).mul fun x hx ↦ ?_
    have hx_ge : T₀ ≤ x := hx; have hT₀_ge2 : (2 : ℝ) ≤ T₀ := le_max_left 2 X₁
    have h_prim : ContinuousOn (fun y ↦ ∫ t in T₀..y, L₀ t) (Icc T₀ (2 * x + 2)) :=
      uIcc_of_le (by linarith : T₀ ≤ 2 * x + 2) ▸
        intervalIntegral.continuousOn_primitive_interval' (hint_L₀ le_rfl (by linarith))
          left_mem_uIcc
    have h1 : ContinuousWithinAt (fun y ↦ ∫ t in T₀..(2 * y), L₀ t) (Ici T₀) x :=
      ((h_prim (2 * x) ⟨by linarith, by linarith⟩).comp
        (continuous_const.mul continuous_id).continuousWithinAt (s := Ici T₀ ∩ Iio (x + 1))
        (fun y hy ↦ ⟨by linarith [hy.1.out], by linarith [hy.2.out]⟩)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))))
    have h2 : ContinuousWithinAt (fun y ↦ ∫ t in T₀..y, L₀ t) (Ici T₀) x :=
      (h_prim x ⟨hx_ge, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio (2 * x + 2), isOpen_Iio, mem_Iio.mpr (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)
    refine (h1.sub h2).congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun y (hy : T₀ ≤ y) ↦ ?_) ?_
    · dsimp only [Pi.sub_apply]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hint_L₀ le_rfl hy) (hint_L₀ (b := 2 * y) hy (by linarith [hT₀_ge2]))]
    · dsimp only [Pi.sub_apply]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hint_L₀ le_rfl hx_ge) (hint_L₀ (b := 2 * x) hx_ge (by linarith [hT₀_ge2]))]
  have hG_meas : Measurable G := by
    have h_comp : Continuous (fun x : ℝ ↦ (max x T₀)⁻¹ * ∫ t in max x T₀..(2 * max x T₀), L₀ t) :=
      hG_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x T₀
    have heq_G : G = fun x : ℝ ↦
        if x ∈ Ici T₀ then (max x T₀)⁻¹ * ∫ t in max x T₀..(2 * max x T₀), L₀ t else 1 := by
      ext x; dsimp only [G]; by_cases hx : x ∈ Ici T₀
      · have hx' : T₀ ≤ x := hx; rw [ite_eq_left hx', ite_eq_left hx, max_eq_left hx']
      · have hx' : ¬ T₀ ≤ x := hx; rw [ite_eq_right hx', ite_eq_right hx]
    exact heq_G ▸ Measurable.ite measurableSet_Ici h_comp.measurable measurable_const
  have hG_lim : Tendsto (fun x ↦ G x / L₁ x) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨U, hU⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp h_unif (ε / 2) (half_pos hε))
    refine ⟨max T₀ U, fun x hx ↦ ?_⟩
    have hx_T₀ : T₀ ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := hT₀_pos.trans_le hx_T₀
    have hLx_pos : 0 < L₁ x := (hX₁ x ((le_max_right _ _).trans hx_T₀)).1
    have h_ae : ∀ᵐ t ∂(volume.restrict (Icc x (2 * x))),
        (1 - ε / 2) * L₁ x ≤ L₀ t ∧ L₀ t ≤ (1 + ε / 2) * L₁ x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine ((ae_restrict_iff' measurableSet_Ioi).mp hL₁_ae.ae_eq_mk).mono fun t ht hmem ↦ ?_
      have ht_eq := ht (mem_Ioi.mpr (by linarith [hmem.1, hx_T₀, (le_max_left 2 X₁ : 2 ≤ T₀)]))
      have hd := hU x ((le_max_right _ _).trans hx) (t / x)
        ⟨(one_le_div hx_pos).mpr hmem.1, (div_le_iff₀ hx_pos).mpr (by linarith [hmem.2])⟩
      rw [div_mul_cancel₀ _ hx_pos.ne', Real.dist_eq, abs_sub_comm, ht_eq] at hd
      exact ⟨((lt_div_iff₀ hLx_pos).mp (by linarith [(abs_lt.mp hd).1])).le,
        ((div_lt_iff₀ hLx_pos).mp (by linarith [(abs_lt.mp hd).2])).le⟩
    have h_low := intervalIntegral.integral_mono_ae_restrict (by linarith : x ≤ 2 * x)
      intervalIntegrable_const (hint_L₀ hx_T₀ (by linarith)) (h_ae.mono fun _ h ↦ h.1)
    have h_high := intervalIntegral.integral_mono_ae_restrict (by linarith : x ≤ 2 * x)
      (hint_L₀ hx_T₀ (by linarith)) intervalIntegrable_const (h_ae.mono fun _ h ↦ h.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_low h_high
    have hden_pos : 0 < x * L₁ x := mul_pos hx_pos hLx_pos
    rw [show G x = x⁻¹ * ∫ t in x..(2 * x), L₀ t from ite_eq_left hx_T₀,
      show x⁻¹ * (∫ t in x..(2 * x), L₀ t) / L₁ x = (∫ t in x..(2 * x), L₀ t) / (x * L₁ x) by
        field_simp [hx_pos.ne', hLx_pos.ne'], Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_div_iff₀ hden_pos).mpr (by nlinarith :
        (1 - ε / 2) * (x * L₁ x) ≤ ∫ t in x..(2 * x), L₀ t)],
      by linarith [(div_le_iff₀ hden_pos).mpr (by nlinarith :
        ∫ t in x..(2 * x), L₀ t ≤ (1 + ε / 2) * (x * L₁ x))]⟩
  have hG_eq : G ~[atTop] L := (isEquivalent_of_tendsto_one hG_lim).trans hL₁_eq
  exact ⟨G, hG_meas, hL.of_isEquivalent hG_eq, hG_eq⟩

/-! ### 2. Monotone Density Theorems at $+\infty$ and $0^+$ -/

private lemma exists_rpow_slope_near_one (β C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ c > (1 : ℝ),
      |C * ((r ^ β - 1) / (r - 1)) - C * β| < ε ∧
      |C * ((c ^ β - 1) / (c - 1)) - C * β| < ε := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ β) β 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := β) (Or.inl one_ne_zero)
  have hsl : Tendsto (fun s : ℝ ↦ C * ((s ^ β - 1) / (s - 1))) (𝓝[≠] 1) (𝓝 (C * β)) :=
    (hd.tendsto_slope.const_mul C).congr fun s ↦ by rw [slope_def_field, Real.one_rpow]
  have h_ball : Metric.ball (C * β) ε ∈ 𝓝 (C * β) := Metric.ball_mem_nhds _ hε
  obtain ⟨r, hr_mem, hr_dist⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsLT zero_lt_one) ((hsl.mono_left (nhdsLT_le_nhdsNE 1)).eventually h_ball))
  obtain ⟨c, hc_mem, hc_dist⟩ := Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin
    ((hsl.mono_left (nhdsGT_le_nhdsNE 1)).eventually h_ball))
  exact ⟨r, hr_mem, c, hc_mem, by simpa [Real.dist_eq] using hr_dist,
    by simpa [Real.dist_eq] using hc_dist⟩

private lemma isEquivalent_of_integral_squeeze {l : Filter ℝ} {ℓ w : ℝ → ℝ} {C β : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hloc : LocallyIntegrableOn w (Ici 0) volume)
    (hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0))
    (hx_pos : ∀ᶠ x in l, 0 < x) (hℓ_pos : ∀ᶠ x in l, 0 < ℓ x)
    (hdiff : ∀ s > (0 : ℝ), Tendsto
      (fun x ↦ ((∫ t in (0 : ℝ)..(s * x), w t) - ∫ t in (0 : ℝ)..x, w t) / (x ^ β * ℓ x))
      l (𝓝 (C * (s ^ β - 1)))) :
    w ~[l] (fun x ↦ C * β * x ^ (β - 1) * ℓ x) := by
  let U : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, w t
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable w volume a b := fun ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hloc.integrableOn_compact_subset (fun t ht ↦ ha.trans ht.1) isCompact_Icc)
  have hCβ : C * β ≠ 0 := (mul_pos hC hβ).ne'
  have hlim : Tendsto (fun x ↦ w x / (x ^ (β - 1) * ℓ x)) l (𝓝 (C * β)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r, hr, c, hc, hre, hce⟩ := exists_rpow_slope_near_one β C hε
    let Ar : ℝ → ℝ := fun x ↦ (U (r * x) - U x) / (x ^ β * ℓ x) / (r - 1)
    let Bc : ℝ → ℝ := fun x ↦ (U (c * x) - U x) / (x ^ β * ℓ x) / (c - 1)
    have hAr : Tendsto Ar l (𝓝 (C * ((r ^ β - 1) / (r - 1)))) := by
      simpa only [mul_div_assoc] using (hdiff r hr.1).div_const (r - 1)
    have hBc : Tendsto Bc l (𝓝 (C * ((c ^ β - 1) / (c - 1)))) := by
      simpa only [mul_div_assoc] using (hdiff c (zero_lt_one.trans hc)).div_const (c - 1)
    have hr1 : C * β - ε < C * ((r ^ β - 1) / (r - 1)) := by linarith [(abs_lt.mp hre).1]
    have hr2 : C * ((r ^ β - 1) / (r - 1)) < C * β + ε := by linarith [(abs_lt.mp hre).2]
    have hc1 : C * β - ε < C * ((c ^ β - 1) / (c - 1)) := by linarith [(abs_lt.mp hce).1]
    have hc2 : C * ((c ^ β - 1) / (c - 1)) < C * β + ε := by linarith [(abs_lt.mp hce).2]
    filter_upwards [hx_pos, hℓ_pos, hAr.eventually (lt_mem_nhds hr1),
      hAr.eventually (gt_mem_nhds hr2), hBc.eventually (lt_mem_nhds hc1),
      hBc.eventually (gt_mem_nhds hc2)] with x hx0 hℓx hAr1 hAr2 hBc1 hBc2
    have hpow : x ^ (β - 1) * x = x ^ β := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_mul_cancel₀ _ hx0.ne']
    have hden : 0 < x ^ (β - 1) * ℓ x := mul_pos (Real.rpow_pos_of_pos hx0 _) hℓx
    have hAeq : Ar x = (U x - U (r * x)) / ((1 - r) * x * (x ^ (β - 1) * ℓ x)) := by
      dsimp only [Ar]; rw [← hpow]
      field_simp [(sub_pos.mpr hr.2).ne', (sub_neg.mpr hr.2).ne, hden.ne', hx0.ne']; ring
    have hBeq : Bc x = (U (c * x) - U x) / ((c - 1) * x * (x ^ (β - 1) * ℓ x)) := by
      dsimp only [Bc]; rw [← hpow]; field_simp [(sub_pos.mpr hc).ne', hden.ne', hx0.ne']
    have hrx : 0 < r * x := mul_pos hr.1 hx0
    have hrx_le : r * x ≤ x := by nlinarith [hr.2]
    have hxc : x ≤ c * x := by nlinarith [hc]
    rw [Real.dist_eq, abs_lt]
    rcases hw_mono with hm | ha
    · have h1 : U x - U (r * x) ≤ (1 - r) * x * w x := by
        have hI := intervalIntegral.integral_mono_on hrx_le (hint hrx.le hrx_le)
          intervalIntegrable_const fun t ht ↦ hm (hrx.trans_le ht.1) hx0 ht.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hI
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hrx.le) (hint hrx.le hrx_le)]
      have h2 : (c - 1) * x * w x ≤ U (c * x) - U x := by
        have hI := intervalIntegral.integral_mono_on hxc intervalIntegrable_const
          (hint hx0.le hxc) fun t ht ↦ hm hx0 (hx0.trans_le ht.1) ht.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hI
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hx0.le) (hint hx0.le hxc)]
      have hlow : Ar x ≤ w x / (x ^ (β - 1) * ℓ x) := by
        rw [hAeq, div_le_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr hr.2) hx0) hden) hden]
        nlinarith [mul_le_mul_of_nonneg_right h1 hden.le]
      have hhigh : w x / (x ^ (β - 1) * ℓ x) ≤ Bc x := by
        rw [hBeq, div_le_div_iff₀ hden (mul_pos (mul_pos (sub_pos.mpr hc) hx0) hden)]
        nlinarith [mul_le_mul_of_nonneg_right h2 hden.le]
      exact ⟨by linarith, by linarith⟩
    · have h1 : (1 - r) * x * w x ≤ U x - U (r * x) := by
        have hI := intervalIntegral.integral_mono_on hrx_le intervalIntegrable_const
          (hint hrx.le hrx_le) fun t ht ↦ ha (hrx.trans_le ht.1) hx0 ht.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hI
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hrx.le) (hint hrx.le hrx_le)]
      have h2 : U (c * x) - U x ≤ (c - 1) * x * w x := by
        have hI := intervalIntegral.integral_mono_on hxc (hint hx0.le hxc)
          intervalIntegrable_const fun t ht ↦ ha hx0 (hx0.trans_le ht.1) ht.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hI
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hx0.le) (hint hx0.le hxc)]
      have hlow : Bc x ≤ w x / (x ^ (β - 1) * ℓ x) := by
        rw [hBeq, div_le_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr hc) hx0) hden) hden]
        nlinarith [mul_le_mul_of_nonneg_right h2 hden.le]
      have hhigh : w x / (x ^ (β - 1) * ℓ x) ≤ Ar x := by
        rw [hAeq, div_le_div_iff₀ hden (mul_pos (mul_pos (sub_pos.mpr hr.2) hx0) hden)]
        nlinarith [mul_le_mul_of_nonneg_right h1 hden.le]
      exact ⟨by linarith, by linarith⟩
  have h1 := hlim.div_const (C * β); rw [div_self hCβ] at h1
  exact isEquivalent_of_tendsto_one (h1.congr fun x ↦ by dsimp only [Pi.div_apply]; field_simp)

/-- Monotone Density Theorem at $+\infty$ for either nondecreasing or nonincreasing functions on
$(0, \infty)$: if $w$ is locally integrable on $[0, \infty)$, monotone or antitone on
$(0, \infty)$, $\beta > 0$, $C > 0$, $L$ is slowly varying at $+\infty$, and
$\int_0^T w(t)\,\mathrm{d}t \sim C T^\beta L(T)$ as $T \to +\infty$, then
$w(t) \sim C \beta t^{\beta - 1} L(t)$ as $t \to +\infty$. -/
theorem IsSlowlyVarying.isEquivalent_of_isEquivalent_integral_of_monotoneOn_or_antitoneOn
    {L w : ℝ → ℝ} {β C : ℝ} (hL : IsSlowlyVarying L) (hβ : 0 < β) (hC : 0 < C)
    (hloc : LocallyIntegrableOn w (Ici 0) volume)
    (hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0))
    (heq : (fun T ↦ ∫ t in (0 : ℝ)..T, w t) ~[atTop] (fun T ↦ C * T ^ β * L T)) :
    w ~[atTop] (fun t ↦ C * β * t ^ (β - 1) * L t) := by
  refine isEquivalent_of_integral_squeeze hC hβ hloc hw_mono (eventually_gt_atTop 0) hL.1
    fun s hs ↦ ?_
  have hg_ne : ∀ᶠ T in atTop, C * T ^ β * L T ≠ 0 :=
    ((eventually_gt_atTop (0 : ℝ)).and hL.eventually_ne_zero).mono fun T ⟨hT, hLT⟩ ↦
      mul_ne_zero (mul_ne_zero hC.ne' (Real.rpow_pos_of_pos hT β).ne') hLT
  have h0 := ((isEquivalent_iff_tendsto_one hg_ne).mp heq).const_mul C; rw [mul_one] at h0
  have h1 : Tendsto (fun T ↦ (∫ t in (0 : ℝ)..T, w t) / (T ^ β * L T)) atTop (𝓝 C) :=
    h0.congr fun T ↦ by dsimp only [Pi.div_apply]; field_simp [hC.ne']
  have hp := ((h1.comp (tendsto_id.const_mul_atTop hs)).mul (hL.tendsto_div hs)).const_mul (s ^ β)
  rw [mul_one, mul_comm (s ^ β) C] at hp
  have h_sc : Tendsto (fun T ↦ (∫ t in (0 : ℝ)..(s * T), w t) / (T ^ β * L T))
      atTop (𝓝 (C * s ^ β)) := hp.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero,
      (tendsto_id.const_mul_atTop hs).eventually hL.eventually_ne_zero] with T hT hLT hLsT
    dsimp only [Function.comp_apply, id_eq] at hLsT ⊢; rw [Real.mul_rpow hs.le hT.le]
    field_simp [(Real.rpow_pos_of_pos hs β).ne', (Real.rpow_pos_of_pos hT β).ne', hLT, hLsT]
  simpa only [sub_div, mul_sub, mul_one] using h_sc.sub h1

/-- Monotone Density Theorem at $+\infty$ for nondecreasing functions on $(0, \infty)$. -/
theorem IsSlowlyVarying.isEquivalent_of_isEquivalent_integral_of_monotoneOn
    {L w : ℝ → ℝ} {β C : ℝ} (hL : IsSlowlyVarying L) (hβ : 0 < β) (hC : 0 < C)
    (hloc : LocallyIntegrableOn w (Ici 0) volume) (hw_mono : MonotoneOn w (Ioi 0))
    (heq : (fun T ↦ ∫ t in (0 : ℝ)..T, w t) ~[atTop] (fun T ↦ C * T ^ β * L T)) :
    w ~[atTop] (fun t ↦ C * β * t ^ (β - 1) * L t) :=
  hL.isEquivalent_of_isEquivalent_integral_of_monotoneOn_or_antitoneOn hβ hC hloc (Or.inl hw_mono)
    heq

/-- Monotone Density Theorem at $+\infty$ for nonincreasing functions on $(0, \infty)$. -/
theorem IsSlowlyVarying.isEquivalent_of_isEquivalent_integral_of_antitoneOn
    {L w : ℝ → ℝ} {β C : ℝ} (hL : IsSlowlyVarying L) (hβ : 0 < β) (hC : 0 < C)
    (hloc : LocallyIntegrableOn w (Ici 0) volume) (hw_anti : AntitoneOn w (Ioi 0))
    (heq : (fun T ↦ ∫ t in (0 : ℝ)..T, w t) ~[atTop] (fun T ↦ C * T ^ β * L T)) :
    w ~[atTop] (fun t ↦ C * β * t ^ (β - 1) * L t) :=
  hL.isEquivalent_of_isEquivalent_integral_of_monotoneOn_or_antitoneOn hβ hC hloc (Or.inr hw_anti)
    heq

/-- Monotone Density Theorem at $0^+$: if $w$ is locally integrable on $[0, \infty)$, monotone or
antitone on $(0, \infty)$, $\beta > 0$, $C > 0$, $L$ is slowly varying at $+\infty$, and
$\int_0^t w(u)\,\mathrm{d}u \sim C t^\beta L(t^{-1})$ as $t \to 0^+$, then
$w(t) \sim C \beta t^{\beta - 1} L(t^{-1})$ as $t \to 0^+$. -/
theorem IsSlowlyVarying.isEquivalent_nhdsGT_zero_of_isEquivalent_integral
    {L w : ℝ → ℝ} {β C : ℝ} (hL : IsSlowlyVarying L) (hβ : 0 < β) (hC : 0 < C)
    (hloc : LocallyIntegrableOn w (Ici 0) volume)
    (hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0))
    (heq : (fun t ↦ ∫ u in (0 : ℝ)..t, w u) ~[𝓝[>] (0 : ℝ)] (fun t ↦ C * t ^ β * L t⁻¹)) :
    w ~[𝓝[>] (0 : ℝ)] (fun t ↦ C * β * t ^ (β - 1) * L t⁻¹) := by
  let ℓ : ℝ → ℝ := fun t ↦ L t⁻¹
  have hℓ : IsSlowlyVaryingAtZero ℓ := isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hL
  refine isEquivalent_of_integral_squeeze (ℓ := ℓ) hC hβ hloc hw_mono self_mem_nhdsWithin hℓ.1
    fun s hs ↦ ?_
  have hg_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ β * ℓ t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hℓ.eventually_ne_zero] with t (ht : 0 < t) hℓt
    exact mul_ne_zero (mul_ne_zero hC.ne' (Real.rpow_pos_of_pos ht β).ne') hℓt
  have h0 := ((isEquivalent_iff_tendsto_one hg_ne).mp heq).const_mul C; rw [mul_one] at h0
  have h1 : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, w u) / (t ^ β * ℓ t)) (𝓝[>] 0) (𝓝 C) :=
    h0.congr fun t ↦ by dsimp only [Pi.div_apply]; field_simp [hC.ne']
  have hmap : Tendsto (fun t : ℝ ↦ s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const_mul s).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun t ht ↦ mul_pos hs ht⟩
  have hp := ((h1.comp hmap).mul (hℓ.tendsto_div hs)).const_mul (s ^ β)
  rw [mul_one, mul_comm (s ^ β) C] at hp
  have h_sc : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..(s * t), w u) / (t ^ β * ℓ t))
      (𝓝[>] 0) (𝓝 (C * s ^ β)) := hp.congr' <| by
    filter_upwards [self_mem_nhdsWithin, hℓ.eventually_ne_zero,
      hmap.eventually hℓ.eventually_ne_zero] with t (ht : 0 < t) hℓt hℓst
    dsimp only [Function.comp_apply]; rw [Real.mul_rpow hs.le ht.le]
    field_simp [(Real.rpow_pos_of_pos hs β).ne', (Real.rpow_pos_of_pos ht β).ne', hℓt, hℓst]
  simpa only [sub_div, mul_sub, mul_one] using h_sc.sub h1

/-! ### 3. Dual-Regime Karamata Abelian and Tauberian Theorems ($s \to +\infty$, $t \to 0^+$) -/

private lemma aestronglyMeasurable_of_exp_neg_mul {w : ℝ → ℝ} {s₀ : ℝ} {S : Set ℝ}
    (h : AEStronglyMeasurable (fun t ↦ Real.exp (-s₀ * t) * w t) (volume.restrict S)) :
    AEStronglyMeasurable w (volume.restrict S) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (s₀ * t) * (Real.exp (-s₀ * t) * w t))
      (volume.restrict S) :=
    ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul h
  refine hm.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Real.exp_add, show s₀ * t + -s₀ * t = 0 by ring, Real.exp_zero, one_mul]

private lemma integrableOn_exp_neg_mul_of_le {w : ℝ → ℝ} {s₀ s : ℝ} {S : Set ℝ}
    (hw : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * w t) S volume)
    (hS : MeasurableSet S) (hpos : ∀ t ∈ S, 0 ≤ t) (hle : s₀ ≤ s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) S volume :=
  hw.norm.mono' (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
    (aestronglyMeasurable_of_exp_neg_mul hw.aestronglyMeasurable))
    ((ae_restrict_mem hS).mono fun t ht ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hpos t ht]))
        (abs_nonneg _))

private lemma locallyIntegrableOn_of_integrableOn_exp_neg {w : ℝ → ℝ}
    (hw1 : IntegrableOn (fun t ↦ Real.exp (-t) * w t) (Ioi 0) volume) :
    LocallyIntegrableOn w (Ici 0) volume := by
  refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K hK_sub hK ↦ ?_
  obtain ⟨B, hB⟩ := hK.bddAbove; let M : ℝ := max 0 B
  have hw_sub : IntegrableOn (fun t ↦ Real.exp (-1 * t) * w t) (Ioc 0 M) volume := by
    simpa only [neg_one_mul] using hw1.mono_set (Ioc_subset_Ioi_self : Ioc 0 M ⊆ Ioi 0)
  have hw_Ioc : IntegrableOn w (Ioc 0 M) volume :=
    (hw_sub.norm.const_mul (Real.exp M)).mono'
      (aestronglyMeasurable_of_exp_neg_mul hw_sub.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
        calc |w t| ≤ Real.exp (M - t) * |w t| :=
              le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (sub_nonneg.mpr ht.2))
          _ = Real.exp M * (Real.exp (-t) * |w t|) := by
              rw [sub_eq_add_neg, Real.exp_add, mul_assoc])
  have h_pt : IntegrableOn w {0} volume := by
    rw [IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
    exact integrable_zero_measure
  exact (h_pt.union hw_Ioc).mono_set fun t ht ↦
    (hK_sub ht).eq_or_lt.imp (·.symm) fun hpos ↦ ⟨hpos, (hB ht).trans (le_max_right _ _)⟩

private lemma continuousOn_laplace_Ioi {w : ℝ → ℝ} {s₀ : ℝ}
    (hw : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * w t) (Ioi 0) volume) :
    ContinuousOn (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t) (Ioi s₀) :=
  continuousOn_of_dominated (bound := fun t ↦ ‖Real.exp (-s₀ * t) * w t‖)
    (fun _ hs ↦ (integrableOn_exp_neg_mul_of_le hw measurableSet_Ioi
      (fun _ ht ↦ ht.out.le) hs.out.le).aestronglyMeasurable)
    (fun _ hs ↦ (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.out, ht.out]))
        (abs_nonneg _)) hw.norm
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦
      ((continuous_id.neg.mul continuous_const).rexp.mul continuous_const).continuousOn)

private lemma setIntegral_Ioi_split_Ioc {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : IntegrableOn f (Ioi 0) volume) :
    ∫ t in Ioi (0 : ℝ), f t = (∫ t in Ioc 0 δ, f t) + ∫ t in Ioi δ, f t := by
  rw [← Ioc_union_Ioi_eq_Ioi hδ.le]
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hδ.le))

private lemma tendsto_laplace_tail_atTop_div {L w : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {δ : ℝ} (hδ : 0 < δ) (β : ℝ)
    (hw1 : IntegrableOn (fun t ↦ Real.exp (-t) * w t) (Ioi 0) volume) :
    Tendsto (fun s : ℝ ↦ (∫ t in Ioi δ, Real.exp (-s * t) * w t) / (s ^ (-β) * L s))
      atTop (𝓝 0) := by
  let C₀ : ℝ := ∫ t in Ioi δ, ‖Real.exp (-t) * w t‖
  have h_num : ∀ s ≥ (1 : ℝ), |∫ t in Ioi δ, Real.exp (-s * t) * w t| ≤
      C₀ * Real.exp (-(s - 1) * δ) := fun s hs ↦ by
    have hwδ : IntegrableOn (fun t ↦ Real.exp (-1 * t) * w t) (Ioi δ) volume := by
      simpa only [neg_one_mul] using hw1.mono_set (Ioi_subset_Ioi hδ.le)
    have hws := integrableOn_exp_neg_mul_of_le hwδ measurableSet_Ioi
      (fun _ ht ↦ (hδ.trans ht).le) hs
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      hws.norm ((hw1.mono_set (Ioi_subset_Ioi hδ.le)).norm.const_mul (Real.exp (-(s - 1) * δ)))
      measurableSet_Ioi fun t ht ↦ ?_).trans_eq (by rw [integral_const_mul, mul_comm]))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [show Real.exp (-s * t) * |w t| = Real.exp (-(s - 1) * t) * (Real.exp (-t) * |w t|) by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.out]))
      (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
  have h_exp : Tendsto (fun s : ℝ ↦ (C₀ * Real.exp δ) * (s ^ (β + 1) * Real.exp (-δ * s)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C₀ * Real.exp δ)).mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β + 1) δ hδ)
  refine squeeze_zero_norm' ?_ (h_exp.div_atTop
    ((hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr fun s ↦ by rw [Real.rpow_one]))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hL.eventually_pos] with s hs hLs
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hden_pos : 0 < s ^ (-β) * L s := mul_pos (Real.rpow_pos_of_pos hs0 _) hLs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  refine (div_le_div_of_nonneg_right (h_num s hs) hden_pos.le).trans_eq ?_
  rw [show Real.exp (-(s - 1) * δ) = Real.exp δ * Real.exp (-δ * s) by
      rw [← Real.exp_add]; congr 1; ring,
    show s ^ (β + 1) = s / s ^ (-β) by
      rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le, div_inv_eq_mul, mul_comm]]
  field_simp [hs0.ne', hLs.ne', (Real.rpow_pos_of_pos hs0 (-β)).ne']

private lemma tendsto_laplace_head_atTop_div {L w : ℝ → ℝ} (hL : IsSlowlyVarying L)
    {δ β M : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hM : 0 ≤ M)
    (hw1 : IntegrableOn (fun t ↦ Real.exp (-t) * w t) (Ioi 0) volume)
    (hL_pos : ∀ x ≥ δ⁻¹, 0 < L x)
    (hpot : ∀ x ≥ δ⁻¹, ∀ y ≥ δ⁻¹, L y / L x ≤ 2 * max ((y / x) ^ (β / 2)) ((y / x) ^ (-(β / 2))))
    (hw_bound : ∀ t ∈ Ioc 0 δ, |w t| ≤ M * (t ^ (β - 1) * L t⁻¹))
    (hw_lim : Tendsto (fun t ↦ w t / (t ^ (β - 1) / Real.Gamma β * L t⁻¹)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun s : ℝ ↦ (∫ t in Ioc 0 δ, Real.exp (-s * t) * w t) / (s ^ (-β) * L s))
      atTop (𝓝 1) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun s u ↦
    (Ioc (0 : ℝ) (s * δ)).indicator (fun u ↦ Real.exp (-u) * w (u / s) / (s ^ (1 - β) * L s)) u
  let bound : ℝ → ℝ := fun u ↦
    2 * M * (u ^ (β / 2 - 1) * Real.exp (-(1 * u)) + u ^ (3 * β / 2 - 1) * Real.exp (-(1 * u)))
  have h_bound_int : Integrable bound μ :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hβ) zero_lt_one).add
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) zero_lt_one)).const_mul
      (2 * M)
  have hF_meas : ∀ᶠ s in atTop, AEStronglyMeasurable (F s) μ := by
    have hw_δ : Integrable ((Ioc (0 : ℝ) δ).indicator w) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (((locallyIntegrableOn_of_integrableOn_exp_neg hw1).integrableOn_compact_subset
          Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs0
    refine ((continuous_neg.rexp.aestronglyMeasurable.mul
      (hw_δ.comp_mul_left' (inv_ne_zero hs0.ne')).aestronglyMeasurable.restrict).mul_const
      (s ^ (1 - β) * L s)⁻¹).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [F, Pi.mul_apply]; by_cases hu : u ∈ Ioc (0 : ℝ) (s * δ)
    · have hsu : s⁻¹ * u ∈ Ioc (0 : ℝ) δ := ⟨mul_pos (inv_pos.mpr hs0) hu.1,
        by rw [← div_eq_inv_mul, div_le_iff₀ hs0]; linarith [hu.2]⟩
      rw [indicator_of_mem hu, indicator_of_mem hsu, div_eq_inv_mul u s, div_eq_mul_inv]
    · have hsu : s⁻¹ * u ∉ Ioc (0 : ℝ) δ := fun h ↦ hu
        ⟨by have hp := mul_pos hs0 h.1; rwa [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at hp,
         by have hp := mul_le_mul_of_nonneg_left h.2 hs0.le
            rwa [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at hp⟩
      rw [indicator_of_notMem hu, indicator_of_notMem hsu, mul_zero, zero_mul]
  have hF_le : ∀ᶠ s in atTop, ∀ᵐ u ∂μ, ‖F s u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 δ⁻¹)] with s hs
    have hs0 : 0 < s := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
    have hs_inv : δ⁻¹ ≤ s := (le_max_right _ _).trans hs
    have hLs_pos : 0 < L s := hL_pos s hs_inv
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu0 : 0 < u)
    dsimp only [F, bound]; by_cases h_mem : u ≤ s * δ
    · rw [indicator_of_mem (s := Ioc (0 : ℝ) (s * δ)) ⟨hu0, h_mem⟩]
      have hus_mem : u / s ∈ Ioc (0 : ℝ) δ :=
        ⟨div_pos hu0 hs0, (div_le_iff₀ hs0).mpr (by linarith)⟩
      have h_pot := hpot s hs_inv (s / u)
        (show δ⁻¹ ≤ s / u by rw [le_div_iff₀ hu0, inv_mul_le_iff₀ hδ]; linarith)
      rw [div_div_cancel_left₀ hs0.ne'] at h_pot
      have h_max_le : max ((u⁻¹) ^ (β / 2)) ((u⁻¹) ^ (-(β / 2))) ≤
          u ^ (-(β / 2)) + u ^ (β / 2) := by
        rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le,
          Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, neg_neg]
        rcases max_choice (u ^ (-(β / 2))) (u ^ (β / 2)) with hm | hm <;> rw [hm] <;>
          linarith [Real.rpow_pos_of_pos hu0 (-(β / 2)), Real.rpow_pos_of_pos hu0 (β / 2)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs0 _) hLs_pos)]
      have h_pow : (u / s) ^ (β - 1) / s ^ (1 - β) = u ^ (β - 1) := by
        rw [Real.div_rpow hu0.le hs0.le, show 1 - β = -(β - 1) by ring, Real.rpow_neg hs0.le,
          div_inv_eq_mul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs0 (β - 1)).ne']
      calc Real.exp (-u) * |w (u / s)| / (s ^ (1 - β) * L s)
          ≤ Real.exp (-u) * (M * ((u / s) ^ (β - 1) * L (u / s)⁻¹)) / (s ^ (1 - β) * L s) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_bound _ hus_mem)
              (Real.exp_nonneg _)) (mul_pos (Real.rpow_pos_of_pos hs0 _) hLs_pos).le
        _ = M * Real.exp (-u) * ((u / s) ^ (β - 1) / s ^ (1 - β)) * (L (s / u) / L s) := by
            rw [inv_div]; ring
        _ ≤ M * Real.exp (-u) * u ^ (β - 1) * (2 * (u ^ (-(β / 2)) + u ^ (β / 2))) := by
            rw [h_pow]; exact mul_le_mul_of_nonneg_left
              (h_pot.trans (mul_le_mul_of_nonneg_left h_max_le two_pos.le)) (by positivity)
        _ = 2 * M * (u ^ (β / 2 - 1) * Real.exp (-(1 * u)) +
              u ^ (3 * β / 2 - 1) * Real.exp (-(1 * u))) := by
            rw [one_mul,
              show M * Real.exp (-u) * u ^ (β - 1) * (2 * (u ^ (-(β / 2)) + u ^ (β / 2))) =
                2 * M * ((u ^ (β - 1) * u ^ (-(β / 2))) * Real.exp (-u) +
                  (u ^ (β - 1) * u ^ (β / 2)) * Real.exp (-u)) by ring,
              ← Real.rpow_add hu0, ← Real.rpow_add hu0]
            congr 3 <;> congr 1 <;> ring
    · rw [indicator_of_notMem (s := Ioc 0 (s * δ)) (fun h ↦ h_mem h.2), norm_zero]; positivity
  have hF_lim : ∀ᵐ u ∂μ,
      Tendsto (fun s ↦ F s u) atTop (𝓝 ((Real.Gamma β)⁻¹ * (u ^ (β - 1) * Real.exp (-u)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu0 : 0 < u)
    have hus_zero : Tendsto (fun s : ℝ ↦ u / s) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
        (eventually_gt_atTop (0 : ℝ)).mono fun _ hs ↦ div_pos hu0 hs⟩
    have h_L_lim : Tendsto (fun s : ℝ ↦ L (u / s)⁻¹ / L s) atTop (𝓝 1) :=
      (hL.tendsto_div (inv_pos.mpr hu0)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s _ ↦ by
        dsimp only; rw [inv_div, show s / u = u⁻¹ * s by ring])
    have h_prod := ((tendsto_const_nhds
      (x := (Real.Gamma β)⁻¹ * (u ^ (β - 1) * Real.exp (-u)))).mul (hw_lim.comp hus_zero)).mul
      h_L_lim
    rw [mul_one, mul_one] at h_prod; refine h_prod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (max δ⁻¹ (u / δ)),
      hL.eventually_pos] with s hs0 hs_ge hLs
    have hu_le : u ≤ s * δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hs_ge)
    have hLsu_ne : L (s / u) ≠ 0 := (hL_pos _ (show δ⁻¹ ≤ s / u by
      rw [le_div_iff₀ hu0, inv_mul_le_iff₀ hδ]; linarith [(le_max_left _ _).trans hs_ge])).ne'
    dsimp only [F, Function.comp_apply]
    rw [indicator_of_mem (s := Ioc (0 : ℝ) (s * δ)) ⟨hu0, hu_le⟩, inv_div,
      Real.div_rpow hu0.le hs0.le, show 1 - β = -(β - 1) by ring, Real.rpow_neg hs0.le]
    field_simp [(Real.Gamma_pos_of_pos hβ).ne', (Real.rpow_pos_of_pos hu0 (β - 1)).ne',
      (Real.rpow_pos_of_pos hs0 (β - 1)).ne', hLs.ne', hLsu_ne]
  have h_dct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int hF_lim
  have hγ := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ zero_lt_one
  rw [div_one, Real.one_rpow, one_mul] at hγ
  have h_int_eval : ∫ u, (Real.Gamma β)⁻¹ * (u ^ (β - 1) * Real.exp (-u)) ∂μ = 1 := by
    change ∫ u in Ioi (0 : ℝ), (Real.Gamma β)⁻¹ * (u ^ (β - 1) * Real.exp (-u)) = 1
    rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi
      (fun u _ ↦ by rw [show -u = -(1 * u) by rw [one_mul]]), hγ,
      inv_mul_cancel₀ (Real.Gamma_pos_of_pos hβ).ne']
  rw [h_int_eval] at h_dct
  refine h_dct.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs0 ↦ ?_)
  change ∫ u in Ioi (0 : ℝ), F s u =
    (∫ t in Ioc 0 δ, Real.exp (-s * t) * w t) / (s ^ (-β) * L s)
  dsimp only [F]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (mul_nonneg hs0.le hδ.le)]
  have h_cov := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u : ℝ ↦ Real.exp (-u) * w (u / s) / (s ^ (1 - β) * L s)) (a := 0) (b := δ) s
  rw [smul_eq_mul, mul_zero] at h_cov
  rw [← h_cov, intervalIntegral.integral_of_le hδ.le,
    setIntegral_congr_fun (g := fun t ↦ Real.exp (-s * t) * w t / (s ^ (1 - β) * L s))
      measurableSet_Ioc (fun t _ ↦ by dsimp only; rw [mul_div_cancel_left₀ t hs0.ne', neg_mul]),
    integral_div, show 1 - β = 1 + -β by ring, Real.rpow_add hs0, Real.rpow_one]
  field_simp [hs0.ne']

/-- Dual-regime Karamata Abelian theorem: if $\beta > 0$, $L$ is slowly varying at $+\infty$,
$t \mapsto \mathrm{e}^{-s t} w(t)$ is integrable on $(0, \infty)$ for every $s > 0$, and
$w(t) \sim (t^{\beta - 1} / \Gamma(\beta)) L(t^{-1})$ as $t \to 0^+$, then
$\int_0^\infty \mathrm{e}^{-s t} w(t)\,\mathrm{d}t \sim s^{-\beta} L(s)$ as $s \to +\infty$. -/
theorem IsSlowlyVarying.isEquivalent_laplace_atTop_of_nhdsGT_zero {L w : ℝ → ℝ} {β : ℝ}
    (hL : IsSlowlyVarying L) (hβ : 0 < β)
    (hw_lap : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume)
    (hweq : w ~[𝓝[>] (0 : ℝ)] (fun t ↦ (t ^ (β - 1) / Real.Gamma β) * L t⁻¹)) :
    (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[atTop]
      (fun s ↦ s ^ (-β) * L s) := by
  have hw1 : IntegrableOn (fun t ↦ Real.exp (-t) * w t) (Ioi 0) volume := by
    simpa only [neg_one_mul] using hw_lap 1 zero_lt_one
  have hw_ae : AEMeasurable (fun x : ℝ ↦ Real.Gamma β * w x⁻¹) (volume.restrict (Ioi 1)) := by
    have h_rpow := ((integrableOn_Ioi_comp_rpow_iff' (fun t ↦ Real.exp (-t) * w t)
      (by norm_num : (-1 : ℝ) ≠ 0)).mpr hw1).mono_set (Ioi_subset_Ioi zero_le_one)
    have h_fac : Measurable (fun x : ℝ ↦ Real.Gamma β * x ^ (2 : ℝ) * Real.exp x⁻¹) :=
      (measurable_const.mul (measurable_id.pow_const 2)).mul
        (Real.continuous_exp.measurable.comp measurable_inv)
    refine (h_fac.aemeasurable.mul h_rpow.aestronglyMeasurable.aemeasurable).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    have hx0 : 0 < x := zero_lt_one.trans hx; dsimp only [Pi.mul_apply, smul_eq_mul]
    rw [show (-1 - 1 : ℝ) = -2 by norm_num, Real.rpow_neg_one,
      show Real.Gamma β * x ^ (2 : ℝ) * Real.exp x⁻¹ *
          (x ^ (-2 : ℝ) * (Real.exp (-x⁻¹) * w x⁻¹)) =
        Real.Gamma β * (x ^ (2 : ℝ) * x ^ (-2 : ℝ)) * (Real.exp x⁻¹ * Real.exp (-x⁻¹)) * w x⁻¹
        by ring,
      ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one, mul_one]
  have hw_inv_eq : (fun x : ℝ ↦ Real.Gamma β * w x⁻¹) ~[atTop] (fun x ↦ x ^ (1 - β) * L x) := by
    refine ((IsEquivalent.refl (u := fun _ : ℝ ↦ Real.Gamma β)).mul
      (hweq.comp_tendsto tendsto_inv_atTop_nhdsGT_zero)).trans
      (EventuallyEq.isEquivalent <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [inv_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, show -(β - 1) = 1 - β by ring]
    field_simp [(Real.Gamma_pos_of_pos hβ).ne']
  obtain ⟨L', hL'_meas, hL', hL'_eq⟩ :=
    hL.exists_measurable_isEquivalent_of_aemeasurable hw_ae hw_inv_eq
  obtain ⟨T₂, hT₂_pos, hL'_pos, hpot'⟩ :=
    hL'.exists_potter_bound hL'_meas one_lt_two (half_pos hβ)
  let δ : ℝ := min 1 T₂⁻¹; have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr hT₂_pos)
  have hT₂_δ : T₂ ≤ δ⁻¹ := (le_inv_comm₀ hT₂_pos hδ).mpr (min_le_right _ _)
  have hweq' : w ~[𝓝[>] (0 : ℝ)] (fun t ↦ (t ^ (β - 1) / Real.Gamma β) * L' t⁻¹) :=
    hweq.trans ((IsEquivalent.refl (u := fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β)).mul
      (hL'_eq.symm.comp_tendsto tendsto_inv_nhdsGT_zero))
  have hg_ne' : ∀ᶠ t : ℝ in 𝓝[>] 0, (t ^ (β - 1) / Real.Gamma β) * L' t⁻¹ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually hL'.eventually_ne_zero] with t (ht : 0 < t) hLt
    exact mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos ht _).ne'
      (Real.Gamma_pos_of_pos hβ).ne') hLt
  have hw_lim' := (isEquivalent_iff_tendsto_one hg_ne').mp hweq'
  obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hw_lim'.eventually (Metric.ball_mem_nhds 1 zero_lt_one)))
  let δ' : ℝ := min δ (η / 2); have hδ' : 0 < δ' := lt_min hδ (half_pos hη)
  have hT₂_δ' : T₂ ≤ δ'⁻¹ := hT₂_δ.trans (inv_anti₀ hδ' (min_le_left _ _))
  let M : ℝ := 2 / Real.Gamma β
  have hw_bound : ∀ t ∈ Ioc (0 : ℝ) δ', |w t| ≤ M * (t ^ (β - 1) * L' t⁻¹) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hd := hη_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη))) ht0
    rw [Real.dist_eq, Pi.div_apply] at hd
    have h_abs : |w t / (t ^ (β - 1) / Real.Gamma β * L' t⁻¹)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
    have h_den_pos : 0 < t ^ (β - 1) / Real.Gamma β * L' t⁻¹ :=
      mul_pos (div_pos (Real.rpow_pos_of_pos ht0 _) (Real.Gamma_pos_of_pos hβ))
        (hL'_pos _ (hT₂_δ'.trans (inv_anti₀ ht0 ht.2)))
    rw [abs_div, abs_of_pos h_den_pos, div_le_iff₀ h_den_pos] at h_abs
    exact h_abs.trans_eq (by dsimp only [M]; ring)
  have h_sum := (tendsto_laplace_head_atTop_div hL' hδ' hβ (by positivity) hw1
    (fun x hx ↦ hL'_pos x (hT₂_δ'.trans hx))
    (fun x hx y hy ↦ hpot' x (hT₂_δ'.trans hx) y (hT₂_δ'.trans hy)) hw_bound hw_lim').add
    (tendsto_laplace_tail_atTop_div hL' hL'_meas hδ' β hw1)
  rw [add_zero] at h_sum
  refine (isEquivalent_of_tendsto_one <| h_sum.congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun s hs0 ↦ ?_).trans
    ((IsEquivalent.refl (u := fun s : ℝ ↦ s ^ (-β))).mul hL'_eq)
  dsimp only [Pi.div_apply, Pi.mul_apply]
  rw [← add_div, ← setIntegral_Ioi_split_Ioc hδ' (hw_lap s hs0)]

private lemma laplace_poly_expand_atTop {f : ℝ → ℝ} (P : ℝ[X]) (s t : ℝ) :
    Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t) := by
  rw [P.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.exp_natCast_mul,
    show Real.exp (-s * t) * (P.coeff j * Real.exp (j * (-s * t))) * f t =
      P.coeff j * ((Real.exp (-s * t) * Real.exp (j * (-s * t))) * f t) by ring,
    ← Real.exp_add]
  congr 3; push_cast; ring

private lemma integrableOn_laplace_poly_mul_atTop {f : ℝ → ℝ}
    (hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (P : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t)
      (Ioi 0) volume :=
  IntegrableOn.congr_fun (integrable_finsetSum _ fun j _ ↦
    (hint (((j + 1 : ℕ) : ℝ) * s) (by positivity)).const_mul (P.coeff j))
    (fun t _ ↦ (laplace_poly_expand_atTop P s t).symm) measurableSet_Ioi

private lemma tendsto_laplace_polynomial_eval_atTop {L f : ℝ → ℝ} (hL : IsSlowlyVarying L)
    {β C : ℝ} (hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hlim : Tendsto (fun s : ℝ ↦ (∫ t in Ioi 0, Real.exp (-s * t) * f t) / (s ^ (-β) * L s))
      atTop (𝓝 C)) (P : ℝ[X]) :
    Tendsto (fun s : ℝ ↦
      (∫ t in Ioi 0, Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t) / (s ^ (-β) * L s))
      atTop (𝓝 (C * P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-β)))) := by
  rw [P.sum_over_range (f := fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-β))
    (fun j ↦ zero_mul (((j + 1 : ℕ) : ℝ) ^ (-β)))]
  have h_term : ∀ j : ℕ, Tendsto (fun s : ℝ ↦
      P.coeff j * ((∫ t in Ioi 0, Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t) /
        (s ^ (-β) * L s))) atTop (𝓝 (P.coeff j * (C * ((j + 1 : ℕ) : ℝ) ^ (-β)))) := fun j ↦ by
    let c : ℝ := (j + 1 : ℕ)
    have hc_pos : 0 < c := by positivity
    have h_map : Tendsto (fun s : ℝ ↦ c * s) atTop atTop := tendsto_id.const_mul_atTop hc_pos
    have h_prod := ((hlim.comp h_map).mul (hL.tendsto_div hc_pos)).const_mul (c ^ (-β))
    rw [mul_one, mul_comm (c ^ (-β))] at h_prod
    refine (h_prod.const_mul (P.coeff j)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero,
      h_map.eventually hL.eventually_ne_zero] with s hs0 hLs hLcs
    let I : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-(c * s) * t) * f t
    let Lcs : ℝ := L (c * s); let Ls : ℝ := L s
    change P.coeff j * (c ^ (-β) * (I / ((c * s) ^ (-β) * Lcs) * (Lcs / Ls))) =
      P.coeff j * (I / (s ^ (-β) * Ls))
    rw [Real.mul_rpow hc_pos.le hs0.le]
    field_simp [(Real.rpow_pos_of_pos hc_pos (-β)).ne', (Real.rpow_pos_of_pos hs0 (-β)).ne',
      show Ls ≠ 0 from hLs, show Lcs ≠ 0 from hLcs]
  have h_sum := tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ ↦ h_term j
  rw [show (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (C * ((j + 1 : ℕ) : ℝ) ^ (-β))) =
    C * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ((j + 1 : ℕ) : ℝ) ^ (-β) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at h_sum
  refine h_sum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s _ ↦ ?_)
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ laplace_poly_expand_atTop P s t),
    integral_finsetSum _ fun j _ ↦
      (hint (((j + 1 : ℕ) : ℝ) * s) (by positivity)).const_mul (P.coeff j), Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, mul_div_assoc]

private lemma exp_step_mul_eq_indicator_atTop {f : ℝ → ℝ} {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    (if Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) then (1 : ℝ) else 0) * f t =
      (Ioc (0 : ℝ) T).indicator f t := by
  have h_iff : Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) ↔ t ≤ T := by
    rw [Real.exp_le_exp]
    exact ⟨fun h ↦ by
      have hm := mul_le_mul_of_nonneg_left h hT.le
      rwa [mul_neg, mul_one, ← mul_assoc, mul_neg, mul_inv_cancel₀ hT.ne', neg_one_mul,
        neg_le_neg_iff] at hm,
      fun h ↦ by have hd := (div_le_one hT).mpr h; rw [div_eq_inv_mul] at hd; linarith⟩
  by_cases htT : t ≤ T
  · rw [ite_eq_left (h_iff.mpr htT), one_mul, indicator_of_mem (s := Ioc (0 : ℝ) T) ⟨ht, htT⟩]
  · rw [ite_eq_right (mt h_iff.mp htT), zero_mul,
      indicator_of_notMem (s := Ioc (0 : ℝ) T) (fun h ↦ htT h.2)]

private lemma integrableOn_indicator_Ioc {f : ℝ → ℝ}
    (hloc : LocallyIntegrableOn f (Ici 0) volume) (T : ℝ) :
    IntegrableOn ((Ioc (0 : ℝ) T).indicator f) (Ioi 0) volume := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
  change IntegrableOn f (Ioc 0 T) (volume.restrict (Ioi 0))
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
    Ioc_subset_Icc_self

private lemma integrableOn_exp_step_mul_atTop {f : ℝ → ℝ}
    (hloc : LocallyIntegrableOn f (Ici 0) volume) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t ↦ (if Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) then (1 : ℝ) else 0) * f t)
      (Ioi 0) volume :=
  IntegrableOn.congr_fun (integrableOn_indicator_Ioc hloc T)
    (fun _ ht ↦ (exp_step_mul_eq_indicator_atTop hT ht).symm) measurableSet_Ioi

/-- Dual-regime Hardy–Littlewood–Karamata Tauberian theorem: if $\beta \ge 0$, $C > 0$,
$L$ is slowly varying at $+\infty$, $t \mapsto \mathrm{e}^{-t} w(t)$ is integrable on
$(0, \infty)$, $w(t) \ge 0$ eventually as $t \to 0^+$, and
$\int_0^\infty \mathrm{e}^{-s t} w(t)\,\mathrm{d}t \sim C s^{-\beta} L(s)$ as $s \to +\infty$,
then $\int_0^t w(u)\,\mathrm{d}u \sim (C / \Gamma(\beta + 1)) t^\beta L(t^{-1})$ as
$t \to 0^+$. -/
theorem IsSlowlyVarying.isEquivalent_integral_nhdsGT_zero_of_laplace_atTop
    {L w : ℝ → ℝ} {β C : ℝ} (hL : IsSlowlyVarying L) (hβ : 0 ≤ β) (hC : 0 < C)
    (hw1 : IntegrableOn (fun t ↦ Real.exp (-t) * w t) (Ioi 0) volume)
    (hw0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ w t)
    (heq : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[atTop]
      (fun s ↦ C * s ^ (-β) * L s)) :
    (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, w u) ~[𝓝[>] (0 : ℝ)]
      (fun t ↦ (C / Real.Gamma (β + 1)) * t ^ β * L t⁻¹) := by
  have hw_loc := locallyIntegrableOn_of_integrableOn_exp_neg hw1
  have hw1' : IntegrableOn (fun t ↦ Real.exp (-1 * t) * w t) (Ioi 0) volume := by
    simpa only [neg_one_mul] using hw1
  have hg_cont : ContinuousOn
      (fun s : ℝ ↦ (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t) / C) (Ioi 1) :=
    (continuousOn_laplace_Ioi hw1').div_const C
  have hg_eq : (fun s : ℝ ↦
      if 1 < s then (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t) / C else 1) ~[atTop]
      (fun s ↦ s ^ (-β) * L s) := by
    have h_ev : (fun s : ℝ ↦
        if 1 < s then (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t) / C else 1) =ᶠ[atTop]
        fun s ↦ C⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t :=
      (eventually_gt_atTop (1 : ℝ)).mono fun _ hs ↦ by
        dsimp only; rw [ite_eq_left hs, div_eq_inv_mul]
    refine h_ev.isEquivalent.trans (((IsEquivalent.refl (u := fun _ : ℝ ↦ C⁻¹)).mul heq).trans
      (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ ?_))
    dsimp only [Pi.mul_apply]; field_simp [hC.ne']
  obtain ⟨L', hL'_meas, hL', hL'_eq⟩ :=
    hL.exists_measurable_isEquivalent (measurable_ite_of_continuousOn_Ioi hg_cont) hg_eq
  obtain ⟨δ, hδ, hδ_w0⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hw0)
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  let w₀ : ℝ → ℝ := (Ioc (0 : ℝ) δ').indicator w
  have hw₀_nonneg : ∀ t > (0 : ℝ), 0 ≤ w₀ t := fun t ht ↦ by
    dsimp only [w₀]; by_cases hmem : t ∈ Ioc (0 : ℝ) δ'
    · rw [indicator_of_mem hmem]
      exact hδ_w0 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]
                      exact hmem.2.trans_lt (half_lt_self hδ)) ht
    · rw [indicator_of_notMem hmem]
  have hint_w₀ : IntegrableOn w₀ (Ioi 0) volume := integrableOn_indicator_Ioc hw_loc δ'
  have hw₀_lap : ∀ s > (0 : ℝ), IntegrableOn (fun t ↦ Real.exp (-s * t) * w₀ t) (Ioi 0) volume :=
    fun s hs ↦ hint_w₀.norm.mono'
      (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
        hint_w₀.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [ht.out])))
  have hw₀_loc : LocallyIntegrableOn w₀ (Ici 0) volume :=
    locallyIntegrableOn_of_integrableOn_exp_neg
      (by simpa only [neg_one_mul] using hw₀_lap 1 zero_lt_one)
  have hw₀_lim : Tendsto (fun s : ℝ ↦
      (∫ t in Ioi 0, Real.exp (-s * t) * w₀ t) / (s ^ (-β) * L' s)) atTop (𝓝 C) := by
    have h_full_eq : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[atTop]
        (fun s ↦ C * (s ^ (-β) * L' s)) :=
      heq.trans (((IsEquivalent.refl (u := fun s : ℝ ↦ C * s ^ (-β))).mul hL'_eq.symm).trans
        (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by
          dsimp only [Pi.mul_apply]; ring))
    have h_den_ne : ∀ᶠ s in atTop, C * (s ^ (-β) * L' s) ≠ 0 :=
      ((eventually_gt_atTop (0 : ℝ)).and hL'.eventually_ne_zero).mono fun s ⟨hs0, hLs⟩ ↦
        mul_ne_zero hC.ne' (mul_ne_zero (Real.rpow_pos_of_pos hs0 _).ne' hLs)
    have h0 := ((isEquivalent_iff_tendsto_one h_den_ne).mp h_full_eq).const_mul C
    rw [mul_one] at h0
    have h_full_lim : Tendsto (fun s : ℝ ↦
        (∫ t in Ioi 0, Real.exp (-s * t) * w t) / (s ^ (-β) * L' s)) atTop (𝓝 C) :=
      h0.congr fun _ ↦ by dsimp only [Pi.div_apply]; field_simp [hC.ne']
    have h_diff := h_full_lim.sub (tendsto_laplace_tail_atTop_div hL' hL'_meas hδ' β hw1)
    rw [sub_zero] at h_diff
    refine h_diff.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
    have hint_s := integrableOn_exp_neg_mul_of_le hw1' measurableSet_Ioi (fun _ ht ↦ ht.out.le) hs
    have h_w₀_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w₀ t =
        ∫ t in Ioc 0 δ', Real.exp (-s * t) * w t := by
      rw [show (fun t : ℝ ↦ Real.exp (-s * t) * w₀ t) =
          (Ioc (0 : ℝ) δ').indicator (fun t ↦ Real.exp (-s * t) * w t) by
            ext t; dsimp only [w₀]; by_cases hm : t ∈ Ioc (0 : ℝ) δ' <;> simp [hm],
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    dsimp only [Pi.div_apply]
    rw [setIntegral_Ioi_split_Ioc hδ' hint_s, ← h_w₀_eq, add_div, add_sub_cancel_right]
  have h_step_eq : ∀ T > (0 : ℝ), ∫ t in (0 : ℝ)..T, w₀ t =
      ∫ t in Ioi (0 : ℝ), (if Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) then (1 : ℝ) else 0) * w₀ t :=
    fun T hT ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi
          (fun _ ht ↦ exp_step_mul_eq_indicator_atTop (f := w₀) hT ht),
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
        intervalIntegral.integral_of_le hT.le]
  have h_tend_w₀ : Tendsto (fun t : ℝ ↦ (∫ u in (0 : ℝ)..t, w₀ u) / (t ^ β * L' t⁻¹))
      (𝓝[>] 0) (𝓝 (C / Real.Gamma (β + 1))) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rcases lt_or_ge a 0 with ha0 | ha0
      · filter_upwards [self_mem_nhdsWithin,
          tendsto_inv_nhdsGT_zero.eventually hL'.eventually_pos] with t (ht : 0 < t) hLt
        rw [intervalIntegral.integral_of_le ht.le]
        exact ha0.trans_le (div_nonneg (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          hw₀_nonneg u hu.1) (mul_pos (Real.rpow_pos_of_pos ht β) hLt).le)
      · let η : ℝ := (C / Real.Gamma (β + 1) - a) / (2 * C)
        obtain ⟨P, hP_le, hP_sum⟩ :=
          exists_polynomial_le_exp_step_div hβ (div_pos (sub_pos.mpr ha) (by positivity) : 0 < η)
        have h_lim_P := (tendsto_laplace_polynomial_eval_atTop hL' hw₀_lap hw₀_lim P).comp
          tendsto_inv_nhdsGT_zero
        have h_target_gt : a < C * P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-β)) := by
          have h1 := mul_le_mul_of_nonneg_left hP_sum hC.le
          have h2 : C * ((Real.Gamma (β + 1))⁻¹ - η) = (a + C / Real.Gamma (β + 1)) / 2 := by
            dsimp only [η]; rw [mul_sub, ← div_eq_mul_inv]; field_simp [hC.ne']; ring
          linarith
        filter_upwards [self_mem_nhdsWithin,
          tendsto_inv_nhdsGT_zero.eventually hL'.eventually_pos,
          h_lim_P.eventually (lt_mem_nhds h_target_gt)] with t (ht : 0 < t) hLt hTP
        dsimp only [Function.comp_apply] at hTP
        rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at hTP
        refine hTP.trans_le (div_le_div_of_nonneg_right ?_
          (mul_pos (Real.rpow_pos_of_pos ht β) hLt).le)
        rw [h_step_eq t ht]
        exact setIntegral_mono_on (integrableOn_laplace_poly_mul_atTop hw₀_lap P (inv_pos.mpr ht))
          (integrableOn_exp_step_mul_atTop hw₀_loc ht) measurableSet_Ioi fun u hu ↦
          mul_le_mul_of_nonneg_right (hP_le _ ⟨Real.exp_nonneg _,
            Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr ht, show (0 : ℝ) < u from hu])⟩)
            (hw₀_nonneg u hu)
    · let η : ℝ := (b - C / Real.Gamma (β + 1)) / (2 * (C + 1))
      obtain ⟨P, hP_ge, hP_sum⟩ :=
        exists_polynomial_ge_exp_step_div hβ (div_pos (sub_pos.mpr hb) (by positivity) : 0 < η)
      have h_lim_P := (tendsto_laplace_polynomial_eval_atTop hL' hw₀_lap hw₀_lim P).comp
        tendsto_inv_nhdsGT_zero
      have h_target_lt : C * P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-β)) < b := by
        have h1 := mul_le_mul_of_nonneg_left hP_sum hC.le
        rw [mul_add, ← div_eq_mul_inv] at h1
        have h2 : C * η < b - C / Real.Gamma (β + 1) := by
          dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [sub_pos.mpr hb]
        linarith
      filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually hL'.eventually_pos,
        h_lim_P.eventually (gt_mem_nhds h_target_lt)] with t (ht : 0 < t) hLt hTP
      dsimp only [Function.comp_apply] at hTP
      rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at hTP
      refine (div_le_div_of_nonneg_right ?_
        (mul_pos (Real.rpow_pos_of_pos ht β) hLt).le).trans_lt hTP
      rw [h_step_eq t ht]
      exact setIntegral_mono_on (integrableOn_exp_step_mul_atTop hw₀_loc ht)
        (integrableOn_laplace_poly_mul_atTop hw₀_lap P (inv_pos.mpr ht)) measurableSet_Ioi
        fun u hu ↦ mul_le_mul_of_nonneg_right (hP_ge _ ⟨Real.exp_nonneg _,
          Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr ht, show (0 : ℝ) < u from hu])⟩)
          (hw₀_nonneg u hu)
  have h_ev : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, w u) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, w₀ u) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hδ') fun t ht ↦ by
      change (∫ u in (0 : ℝ)..t, w u) = ∫ u in (0 : ℝ)..t, w₀ u
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦
        (indicator_of_mem (s := Ioc (0 : ℝ) δ') ⟨hu.1, hu.2.trans ht.2.le⟩ w).symm
  have hc_pos : 0 < C / Real.Gamma (β + 1) := div_pos hC (Real.Gamma_pos_of_pos (by linarith))
  have h1 := h_tend_w₀.div_const (C / Real.Gamma (β + 1)); rw [div_self hc_pos.ne'] at h1
  have h2 : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, w₀ u) ~[𝓝[>] (0 : ℝ)]
      (fun t ↦ (C / Real.Gamma (β + 1)) * t ^ β * L' t⁻¹) :=
    isEquivalent_of_tendsto_one (h1.congr fun _ ↦ by dsimp only [Pi.div_apply]; field_simp)
  exact (h_ev.isEquivalent.trans h2).trans
    ((IsEquivalent.refl (u := fun t : ℝ ↦ (C / Real.Gamma (β + 1)) * t ^ β)).mul
      (hL'_eq.comp_tendsto tendsto_inv_nhdsGT_zero))

/-! ### 4. Full Karamata–Feller Tauberian Equivalences for Monotone Functions -/

/-- Karamata–Feller Tauberian equivalence at $s \to +\infty$ / $t \to 0^+$ for monotone
functions on $(0, \infty)$: for $\beta > 0$, slowly varying $L_1$, $w$ monotone or antitone on
$(0, \infty)$, and $\mathrm{e}^{-s t} w(t)$ integrable on $(0, \infty)$ for every $s > 0$,
$\int_0^\infty \mathrm{e}^{-s t} w(t)\,\mathrm{d}t \sim s^{-\beta} L_1(s)$ as $s \to +\infty$ if
and only if $w(t) \sim (t^{\beta - 1} / \Gamma(\beta)) L_1(t^{-1})$ as $t \to 0^+$. -/
theorem karamata_feller_atTop_iff_nhdsGT_zero {L₁ w : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hL₁ : IsSlowlyVarying L₁)
    (hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0))
    (hw_lap : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume) :
    ((fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[atTop]
      (fun s ↦ s ^ (-β) * L₁ s)) ↔
      (w ~[𝓝[>] (0 : ℝ)] (fun t ↦ (t ^ (β - 1) / Real.Gamma β) * L₁ t⁻¹)) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ hL₁.isEquivalent_laplace_atTop_of_nhdsGT_zero hβ hw_lap heq⟩
  have hw1 : IntegrableOn (fun t ↦ Real.exp (-t) * w t) (Ioi 0) volume := by
    simpa only [neg_one_mul] using hw_lap 1 zero_lt_one
  have hw_loc := locallyIntegrableOn_of_integrableOn_exp_neg hw1
  have hg_ev : (fun s : ℝ ↦ if 1 < s then ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t else 1)
      =ᶠ[atTop] fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ hs ↦ ite_eq_left hs
  obtain ⟨L₁', hL₁'_meas, hL₁', hL₁'_eq⟩ := hL₁.exists_measurable_isEquivalent
    (measurable_ite_of_continuousOn_Ioi (continuousOn_laplace_Ioi (hw_lap 1 zero_lt_one)))
    (hg_ev.isEquivalent.trans heq)
  have heq' : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[atTop]
      (fun s ↦ s ^ (-β) * L₁' s) :=
    heq.trans ((IsEquivalent.refl (u := fun s : ℝ ↦ s ^ (-β))).mul hL₁'_eq.symm)
  have hw0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ w t := by
    by_contra h_neg
    have h_exist : ∃ t₀ > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) t₀, w t ≤ 0 := by
      rcases hw_mono with hm | ha
      · rw [Filter.not_eventually, Filter.frequently_iff_seq_forall] at h_neg
        obtain ⟨u, hu_tend, hu_neg⟩ := h_neg
        obtain ⟨k, hk_pos, hk_neg⟩ := ((hu_tend.eventually eventually_mem_nhdsWithin).and
          (Eventually.of_forall hu_neg)).exists
        exact ⟨u k, hk_pos, fun t ht ↦ (hm ht.1 hk_pos ht.2).trans (not_le.mp hk_neg).le⟩
      · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
        by_contra ht_pos; push Not at ht_pos
        exact h_neg (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.1) fun s hs ↦
          ht_pos.le.trans (ha hs.1 ht.1 hs.2.le))
    obtain ⟨t₀, ht₀, hw_nonpos⟩ := h_exist
    have h_ev_bound : ∀ᶠ u in atTop,
        (∫ t in Ioi 0, Real.exp (-u * t) * w t) / (u ^ (-β) * L₁' u) ≤
          (∫ t in Ioi t₀, Real.exp (-u * t) * w t) / (u ^ (-β) * L₁' u) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL₁'.eventually_pos] with u hu0 hLu
      have h_split := setIntegral_Ioi_split_Ioc ht₀ (hw_lap u hu0)
      have h_head : ∫ t in Ioc 0 t₀, Real.exp (-u * t) * w t ≤ 0 :=
        setIntegral_nonpos measurableSet_Ioc fun t ht ↦
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hw_nonpos t ht)
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos (Real.rpow_pos_of_pos hu0 _) hLu).le
    have h_den_ne : ∀ᶠ u in atTop, u ^ (-β) * L₁' u ≠ 0 :=
      ((eventually_gt_atTop (0 : ℝ)).and hL₁'.eventually_ne_zero).mono fun u ⟨hu0, hLu⟩ ↦
        mul_ne_zero (Real.rpow_pos_of_pos hu0 _).ne' hLu
    linarith [le_of_tendsto_of_tendsto ((isEquivalent_iff_tendsto_one h_den_ne).mp heq')
      (tendsto_laplace_tail_atTop_div hL₁' hL₁'_meas ht₀ β hw1) h_ev_bound]
  have h_int_eq := hL₁.isEquivalent_integral_nhdsGT_zero_of_laplace_atTop hβ.le one_pos hw1 hw0
    (by simpa only [one_mul] using heq)
  refine (hL₁.isEquivalent_nhdsGT_zero_of_isEquivalent_integral hβ
    (div_pos one_pos (Real.Gamma_pos_of_pos (by linarith))) hw_loc hw_mono h_int_eq).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ ?_)
  rw [Real.Gamma_add_one hβ.ne']; field_simp [hβ.ne', (Real.Gamma_pos_of_pos hβ).ne']

/-- Karamata–Feller Tauberian equivalence at $s \to 0^+$ / $t \to +\infty$ for monotone
functions on $(0, \infty)$: for $\beta > 0$, slowly varying $L_2$, $w$ monotone or antitone on
$(0, \infty)$, and $\mathrm{e}^{-s t} w(t)$ integrable on $(0, \infty)$ for every $s > 0$,
$\int_0^\infty \mathrm{e}^{-s t} w(t)\,\mathrm{d}t \sim s^{-\beta} L_2(s^{-1})$ as $s \to 0^+$ if
and only if $w(t) \sim (t^{\beta - 1} / \Gamma(\beta)) L_2(t)$ as $t \to +\infty$. -/
theorem karamata_feller_nhdsGT_zero_iff_atTop {L₂ w : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hL₂ : IsSlowlyVarying L₂)
    (hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0))
    (hw_lap : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume) :
    ((fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[𝓝[>] (0 : ℝ)]
      (fun s ↦ s ^ (-β) * L₂ s⁻¹)) ↔
      (w ~[atTop] (fun t ↦ (t ^ (β - 1) / Real.Gamma β) * L₂ t)) := by
  have hw1 : IntegrableOn (fun t ↦ Real.exp (-t) * w t) (Ioi 0) volume := by
    simpa only [neg_one_mul] using hw_lap 1 zero_lt_one
  have hw_loc := locallyIntegrableOn_of_integrableOn_exp_neg hw1
  constructor
  · intro heq
    let lap : ℝ → ℝ := fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t
    have hcont_lap : ContinuousOn lap (Ioi 0) := fun s (hs : 0 < s) ↦
      ((continuousOn_laplace_Ioi (hw_lap (s / 2) (half_pos hs)) s
        (half_lt_self hs)).continuousAt (Ioi_mem_nhds (half_lt_self hs))).continuousWithinAt
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ lap x⁻¹) (Ioi 0) :=
      hcont_lap.comp (continuousOn_id.inv₀ fun _ hx ↦ hx.out.ne') fun _ hx ↦ inv_pos.mpr hx
    have hg_eq : (fun x : ℝ ↦ if 0 < x then lap x⁻¹ else 1) ~[atTop]
        (fun x ↦ x ^ β * L₂ x) := by
      have h_ev : (fun x : ℝ ↦ if 0 < x then lap x⁻¹ else 1) =ᶠ[atTop] fun x ↦ lap x⁻¹ :=
        (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ ite_eq_left hx
      refine h_ev.isEquivalent.trans ((heq.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).trans
        (EventuallyEq.isEquivalent <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_))
      dsimp only [Function.comp_apply]
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg, inv_inv]
    obtain ⟨L₂', hL₂'_meas, hL₂', hL₂'_eq⟩ :=
      hL₂.exists_measurable_isEquivalent (measurable_ite_of_continuousOn_Ioi hcont_inv) hg_eq
    have heq' : lap ~[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ (-β) * L₂' s⁻¹) :=
      heq.trans ((IsEquivalent.refl (u := fun s : ℝ ↦ s ^ (-β))).mul
        (hL₂'_eq.symm.comp_tendsto tendsto_inv_nhdsGT_zero))
    have h_den_top : Tendsto (fun s : ℝ ↦ s ^ (-β) * L₂' s⁻¹) (𝓝[>] 0) atTop :=
      ((hL₂'.tendsto_rpow_mul_atTop hL₂'_meas hβ).comp tendsto_inv_nhdsGT_zero).congr'
        (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
          dsimp only [Function.comp_apply]; rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le])
    have h_den_ne : ∀ᶠ s : ℝ in 𝓝[>] 0, s ^ (-β) * L₂' s⁻¹ ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin,
        tendsto_inv_nhdsGT_zero.eventually hL₂'.eventually_ne_zero] with s (hs : 0 < s) hLs
      exact mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' hLs
    have hlap_lim1 := (isEquivalent_iff_tendsto_one h_den_ne).mp heq'
    have hlap_top : Tendsto lap (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono' _ ?_ (h_den_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [self_mem_nhdsWithin,
        tendsto_inv_nhdsGT_zero.eventually hL₂'.eventually_pos,
        hlap_lim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with s (hs : 0 < s)
        hLs hgt
      dsimp only [Pi.div_apply] at hgt
      exact ((lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hs _) hLs)).mp hgt).le
    have hw_ev : ∀ᶠ t in atTop, 0 ≤ w t := by
      by_contra h_neg
      have h_ex : ∃ T₀ > (0 : ℝ), ∀ t ≥ T₀, w t ≤ 0 := by
        rcases hw_mono with hm | ha
        · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
          by_contra ht_pos; push Not at ht_pos
          have ht0 : 0 < t := zero_lt_one.trans_le ht
          exact h_neg ((eventually_ge_atTop t).mono fun u hu ↦
            ht_pos.le.trans (hm ht0 (ht0.trans_le hu) hu))
        · rw [Filter.not_eventually] at h_neg
          obtain ⟨T₀, hT₀_ge, hT₀_neg⟩ := Filter.frequently_atTop.mp h_neg 1
          have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge
          exact ⟨T₀, hT₀_pos, fun t ht ↦
            (ha hT₀_pos (hT₀_pos.trans_le ht) ht).trans (not_le.mp hT₀_neg).le⟩
      obtain ⟨T₀, hT₀, hw_nonpos⟩ := h_ex
      have hw_T₀ : IntegrableOn w (Ioc 0 T₀) volume :=
        (hw_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      let B : ℝ := ∫ t in Ioc 0 T₀, |w t|
      obtain ⟨s, hs0, hs_gt⟩ :=
        (eventually_mem_nhdsWithin.and (hlap_top.eventually (eventually_gt_atTop B))).exists
      have hint_s := hw_lap s hs0
      have h_split := setIntegral_Ioi_split_Ioc hT₀ hint_s
      have h_tail_le : ∫ t in Ioi T₀, Real.exp (-s * t) * w t ≤ 0 :=
        setIntegral_nonpos measurableSet_Ioi fun t ht ↦
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hw_nonpos t ht.out.le)
      have h_head_le : ∫ t in Ioc 0 T₀, Real.exp (-s * t) * w t ≤ B :=
        (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (hint_s.mono_set Ioc_subset_Ioi_self).norm hw_T₀.norm
            measurableSet_Ioc fun t ht ↦ by
              simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_left (abs_nonneg _)
                (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < s from hs0, ht.1]))))
      dsimp only [lap] at hs_gt; linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hw_ev
    let T₀ : ℝ := max 1 T₁
    have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_left _ _)
    let w_plus : ℝ → ℝ := (Ioi T₀).indicator w
    have hw_plus_0 : ∀ t > (0 : ℝ), 0 ≤ w_plus t := fun t _ ↦ by
      dsimp only [w_plus]; by_cases ht : t ∈ Ioi T₀
      · rw [indicator_of_mem ht]; exact hT₁ t ((le_max_right _ _).trans ht.out.le)
      · rw [indicator_of_notMem ht]
    have hw_plus_lap : ∀ s > (0 : ℝ),
        IntegrableOn (fun t ↦ Real.exp (-s * t) * w_plus t) (Ioi 0) volume := fun s hs ↦
      IntegrableOn.congr_fun (Integrable.indicator (hw_lap s hs) (s := Ioi T₀) measurableSet_Ioi)
        (fun t _ ↦ by dsimp only [w_plus]; by_cases ht : t ∈ Ioi T₀ <;> simp [ht])
        measurableSet_Ioi
    have hw_plus_loc : LocallyIntegrableOn w_plus (Ici 0) volume :=
      locallyIntegrableOn_of_integrableOn_exp_neg
        (by simpa only [neg_one_mul] using hw_plus_lap 1 zero_lt_one)
    have h_head_zero : Tendsto (fun s : ℝ ↦
        (∫ t in Ioc 0 T₀, Real.exp (-s * t) * w t) / (s ^ (-β) * L₂' s⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have hw_T₀ : IntegrableOn w (Ioc 0 T₀) volume :=
        (hw_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := ∫ t in Ioc 0 T₀, |w t|)).div_atTop h_den_top)
      filter_upwards [self_mem_nhdsWithin,
        tendsto_inv_nhdsGT_zero.eventually hL₂'.eventually_pos] with s (hs : 0 < s) hLs
      have hpos : 0 < s ^ (-β) * L₂' s⁻¹ := mul_pos (Real.rpow_pos_of_pos hs _) hLs
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      refine div_le_div_of_nonneg_right ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        ).trans (setIntegral_mono_on ((hw_lap s hs).mono_set Ioc_subset_Ioi_self).norm hw_T₀.norm
          measurableSet_Ioc fun t ht ↦ ?_)) hpos.le
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    have heq_plus : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w_plus t) ~[𝓝[>] 0]
        (fun s ↦ 1 * s ^ (-β) * L₂' s⁻¹) := by
      have h_sub := hlap_lim1.sub h_head_zero; rw [sub_zero] at h_sub
      refine isEquivalent_of_tendsto_one (h_sub.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have h_wp : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w_plus t =
          ∫ t in Ioi T₀, Real.exp (-s * t) * w t := by
        rw [show (fun t : ℝ ↦ Real.exp (-s * t) * w_plus t) =
            (Ioi T₀).indicator (fun t ↦ Real.exp (-s * t) * w t) by
              ext t; dsimp only [w_plus]; by_cases ht : t ∈ Ioi T₀ <;> simp [ht],
          setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hT₀_pos.le)]
      dsimp only [lap, Pi.div_apply]
      rw [one_mul, setIntegral_Ioi_split_Ioc hT₀_pos (hw_lap s hs), ← h_wp, add_div,
        add_sub_cancel_left]
    have h_int_plus : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, w_plus t) ~[atTop]
        (fun T ↦ (1 / Real.Gamma (β + 1)) * (T ^ β * L₂' T)) :=
      (hL₂'.isEquivalent_integral_of_isEquivalent_laplace hβ.le one_pos
        hw_plus_loc hw_plus_lap hw_plus_0 heq_plus).trans
        (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hc_pos : 0 < 1 / Real.Gamma (β + 1) :=
      div_pos one_pos (Real.Gamma_pos_of_pos (by linarith))
    have h_den_T_ne : ∀ᶠ T in atTop, (1 / Real.Gamma (β + 1)) * (T ^ β * L₂' T) ≠ 0 :=
      ((eventually_gt_atTop (0 : ℝ)).and hL₂'.eventually_ne_zero).mono fun T ⟨hT, hLT⟩ ↦
        mul_ne_zero hc_pos.ne' (mul_ne_zero (Real.rpow_pos_of_pos hT β).ne' hLT)
    have h_add := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T₀, w t) |>.div_atTop
      ((hL₂'.tendsto_rpow_mul_atTop hL₂'_meas hβ).const_mul_atTop hc_pos)).add
      ((isEquivalent_iff_tendsto_one h_den_T_ne).mp h_int_plus)
    rw [zero_add] at h_add
    have h_w' : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, w t) ~[atTop]
        (fun T ↦ (1 / Real.Gamma (β + 1)) * (T ^ β * L₂' T)) :=
      isEquivalent_of_tendsto_one <| h_add.congr' <| (eventually_ge_atTop T₀).mono fun T hT ↦ by
        have hint : ∀ {f : ℝ → ℝ}, LocallyIntegrableOn f (Ici 0) volume → ∀ {a b : ℝ},
            0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun hf _ _ ha hab ↦
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (hf.integrableOn_compact_subset (fun _ ht ↦ ha.trans ht.1) isCompact_Icc)
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint hw_loc le_rfl hT₀_pos.le) (hint hw_loc hT₀_pos.le hT)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hint hw_plus_loc le_rfl hT₀_pos.le) (hint hw_plus_loc hT₀_pos.le hT)
        have h_z : ∫ t in (0 : ℝ)..T₀, w_plus t = 0 := by
          rw [intervalIntegral.integral_of_le hT₀_pos.le, setIntegral_congr_fun measurableSet_Ioc
            (fun _ ht ↦ indicator_of_notMem (not_lt.mpr ht.2) w), integral_zero]
        have h_eq_seg : ∫ t in T₀..T, w_plus t = ∫ t in T₀..T, w t := by
          rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
          exact setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ indicator_of_mem ht.1 w
        dsimp only [Pi.div_apply]
        rw [← add_div, show (∫ t in (0 : ℝ)..T₀, w t) + ∫ t in (0 : ℝ)..T, w_plus t =
          ∫ t in (0 : ℝ)..T, w t by linarith]
    have h_int_w : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, w t) ~[atTop]
        (fun T ↦ (1 / Real.Gamma (β + 1)) * T ^ β * L₂ T) :=
      (h_w'.trans (EventuallyEq.isEquivalent
        (v := fun T ↦ (1 / Real.Gamma (β + 1)) * T ^ β * L₂' T)
        (Eventually.of_forall fun _ ↦ by dsimp only; ring))).trans
        ((IsEquivalent.refl (u := fun T : ℝ ↦ (1 / Real.Gamma (β + 1)) * T ^ β)).mul hL₂'_eq)
    refine (hL₂.isEquivalent_of_isEquivalent_integral_of_monotoneOn_or_antitoneOn hβ hc_pos hw_loc
      hw_mono h_int_w).trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ ?_)
    rw [Real.Gamma_add_one hβ.ne']; field_simp [hβ.ne', (Real.Gamma_pos_of_pos hβ).ne']
  · intro heq
    have hw_meas : Measurable (fun t ↦ Real.Gamma β * (Ioi (0 : ℝ)).indicator w t) :=
      (measurable_indicator_Ioi_of_monotoneOn_or_antitoneOn hw_mono).const_mul _
    have h_ind_eq : (fun t ↦ Real.Gamma β * (Ioi (0 : ℝ)).indicator w t) ~[atTop]
        (fun t ↦ t ^ (β - 1) * L₂ t) := by
      have h_ev : (fun t ↦ Real.Gamma β * (Ioi (0 : ℝ)).indicator w t) =ᶠ[atTop]
          (fun t ↦ Real.Gamma β * w t) :=
        (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by dsimp only; rw [indicator_of_mem ht]
      refine h_ev.isEquivalent.trans (((IsEquivalent.refl (u := fun _ : ℝ ↦ Real.Gamma β)).mul
        heq).trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ ?_))
      dsimp only [Pi.mul_apply]; field_simp [(Real.Gamma_pos_of_pos hβ).ne']
    obtain ⟨L₂', hL₂'_meas, hL₂', hL₂'_eq⟩ :=
      hL₂.exists_measurable_isEquivalent hw_meas h_ind_eq
    have heq' : w ~[atTop] (fun t ↦ t ^ (β - 1) * ((Real.Gamma β)⁻¹ * L₂' t)) :=
      heq.trans (((IsEquivalent.refl (u := fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β)).mul
        hL₂'_eq.symm).trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by
          dsimp only [Pi.mul_apply]; ring))
    have h_ab := (hL₂'.const_mul (inv_pos.mpr (Real.Gamma_pos_of_pos hβ))
      ).isEquivalent_integral_exp_neg_mul (measurable_const.mul hL₂'_meas)
      (by linarith : -1 < β - 1) hw_loc heq'
    have h_ab' : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[𝓝[>] (0 : ℝ)]
        (fun s ↦ s ^ (-β) * L₂' s⁻¹) :=
      h_ab.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by
        dsimp only; rw [sub_add_cancel]; field_simp [(Real.Gamma_pos_of_pos hβ).ne'])
    exact h_ab'.trans ((IsEquivalent.refl (u := fun s : ℝ ↦ s ^ (-β))).mul
      (hL₂'_eq.comp_tendsto tendsto_inv_nhdsGT_zero))

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity power-law witness: for every $\beta > 0$, $w(t) = t^{\beta - 1} / \Gamma(\beta)$
is monotone (nondecreasing for $\beta \ge 1$ and nonincreasing for $0 < \beta < 1$), Laplace
integrable for every $s > 0$, and satisfies $\int_0^\infty \mathrm{e}^{-s t} w(t)\,\mathrm{d}t
\sim s^{-\beta}$ both as $s \to +\infty$ and as $s \to 0^+$. -/
theorem isEquivalent_laplace_rpow_div_gamma_atTop_and_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    (MonotoneOn (fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β) (Ioi 0) ∨
      AntitoneOn (fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β) (Ioi 0)) ∧
      (∀ s > 0, IntegrableOn
        (fun t ↦ Real.exp (-s * t) * (t ^ (β - 1) / Real.Gamma β)) (Ioi 0) volume) ∧
      ((fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * (t ^ (β - 1) / Real.Gamma β)) ~[atTop]
        (fun s ↦ s ^ (-β))) ∧
      ((fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * (t ^ (β - 1) / Real.Gamma β))
        ~[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ (-β))) := by
  have hΓ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have h_mono : MonotoneOn (fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β) (Ioi 0) ∨
      AntitoneOn (fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β) (Ioi 0) :=
    (le_or_gt 1 β).imp
      (fun _ _ hx _ _ hxy ↦
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.out.le hxy (by linarith)) hΓ.le)
      (fun _ _ hx _ _ hxy ↦
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx.out hxy (by linarith)) hΓ.le)
  have h_lap : ∀ s > 0, IntegrableOn
      (fun t ↦ Real.exp (-s * t) * (t ^ (β - 1) / Real.Gamma β)) (Ioi 0) volume := fun s hs ↦
    IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hβ hs).div_const
      (Real.Gamma β)) (fun _ _ ↦ by rw [neg_mul]; ring) measurableSet_Ioi
  have h_eval : ∀ s > (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (β - 1) / Real.Gamma β) = s ^ (-β) := by
    intro s hs
    rw [show ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (β - 1) / Real.Gamma β) =
          (Real.Gamma β)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-(s * t)) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]; ring,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hs, one_div, Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le]
    field_simp [hΓ.ne']
  exact ⟨h_mono, h_lap, EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono h_eval),
    EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono h_eval)⟩

/-- Sharpness counterexample: there exists a nonnegative continuous function $w : \mathbb{R} \to
\mathbb{R}$ whose Laplace transform satisfies
$\int_0^\infty \mathrm{e}^{-s t} w(t)\,\mathrm{d}t \sim s^{-1}$ as $s \to 0^+$, yet $w(t)$ is not
asymptotically equivalent to $1$ as $t \to +\infty$, showing monotonicity cannot be omitted. -/
theorem exists_nonneg_laplace_isEquivalent_not_isEquivalent_atTop :
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧ Continuous w ∧
      (∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume) ∧
      ((fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[𝓝[>] (0 : ℝ)]
        (fun s ↦ s ^ (-(1 : ℝ)))) ∧
      ¬ (w ~[atTop] (fun _ ↦ (1 : ℝ))) := by
  let w : ℝ → ℝ := fun t ↦ 1 + Real.sin t
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦ by linarith [Real.neg_one_le_sin t]
  have hw_cont : Continuous w := continuous_const.add Real.continuous_sin
  have h_lap : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume :=
    fun s hs ↦ ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul 2).mono'
      (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
        hw_cont.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hw_nonneg t)]
        norm_num; dsimp only [w]; nlinarith [Real.sin_le_one t, Real.exp_pos (-(s * t))])
  have h_eval : ∀ s > (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t = s⁻¹ + 1 / (1 + s ^ 2) := fun s hs ↦ by
    have h1 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    have h_sin : IntegrableOn (fun t ↦ Real.exp (-s * t) * Real.sin t) (Ioi 0) volume :=
      h1.norm.mono' (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
        Real.continuous_sin.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono
          fun t _ ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one t))
    rw [show ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t =
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t)) +
          ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.sin t by
          rw [← integral_add h1 h_sin]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [w]; ring,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0, mul_zero, Real.exp_zero, neg_div, div_neg,
      neg_neg, one_div,
      show ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.sin t = 1 / (1 + s ^ 2) by
        simpa only [neg_mul, mul_comm s] using TauCeti.integral_Ioi_exp_neg_mul_mul_sin hs]
  have h_asymp : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * w t) ~[𝓝[>] (0 : ℝ)]
      (fun s ↦ s ^ (-(1 : ℝ))) := by
    have h_lim : Tendsto (fun s : ℝ ↦ 1 + s / (1 + s ^ 2)) (𝓝[>] 0) (𝓝 (1 + 0 / (1 + 0 ^ 2))) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| tendsto_const_nhds.add
        (continuous_id.continuousAt.div
          (continuousAt_const.add (continuous_id.pow 2).continuousAt) (by norm_num)).tendsto
    rw [zero_pow two_ne_zero, add_zero, div_one, add_zero] at h_lim
    refine isEquivalent_of_tendsto_one (h_lim.congr' <|
      eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_)
    dsimp only [Pi.div_apply]; rw [h_eval s hs, Real.rpow_neg_one]
    field_simp [hs.ne', (by positivity : 1 + s ^ 2 ≠ 0)]
  have h_not : ¬ (w ~[atTop] (fun _ ↦ (1 : ℝ))) := fun h ↦ by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp
      ((isEquivalent_const_iff_tendsto one_ne_zero).mp h) (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt (T / (2 * Real.pi))
    let t : ℝ := 2 * Real.pi * n + Real.pi / 2
    have h_dist := hT t (by
      dsimp only [t]
      nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn, Real.pi_pos])
    have hw_val : w t = 2 := by
      dsimp only [w, t]
      rw [show 2 * Real.pi * (n : ℝ) + Real.pi / 2 = Real.pi / 2 + n * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      norm_num
    rw [Real.dist_eq, hw_val] at h_dist; norm_num at h_dist
  exact ⟨w, hw_nonneg, hw_cont, h_lap, h_asymp, h_not⟩

end Asymptotics
