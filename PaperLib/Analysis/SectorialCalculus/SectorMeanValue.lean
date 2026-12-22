module

public import PaperLib.Analysis.SectorialCalculus.PosMulHaar
public import PaperLib.Analysis.SectorialCalculus.Sector

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Polar Disintegration and Sectorial Holomorphic Mean-Value Inequalities

This module develops polar disintegration on complex sectors, monotone exhaustion limits as the
truncation radius tends to $0^+$, and the sharp radial-to-area holomorphic $L^2$ mean-value
inequality on open sectors $\Sigma_\alpha$ ($0 < \alpha < \pi / 2$) for functions valued in an
arbitrary complex Banach space `X`:

$$
  \left(\int_0^\infty \|h(t)\|^2 \,\frac{\mathrm{d}t}{t}\right)^{1/2}
    \le \sqrt{\frac{2}{\pi \sin \alpha}}
      \left(\int_{\Sigma_\alpha} \|h(z)\|^2 \,\frac{\mathrm{d}A(z)}{|z|^2}\right)^{1/2}.
$$

## Main declarations

- **Monotone exhaustion and radial cube-inverse integral (`MeasureTheory`)**:
  `tendsto_setLIntegral_posMulHaar_Ioi_nhdsWithin_zero`, `setLIntegral_Ioo_inv_pow_three`.
- **Polar disintegration and exhaustion on sectors (`Complex`)**:
  `setLIntegral_truncatedSector_mul_inv_norm_sq`,
  `setLIntegral_truncatedSector_mul_inv_norm_sq_ae`,
  `setLIntegral_openSector_mul_inv_norm_sq`,
  `setLIntegral_openSector_mul_inv_norm_sq_ae`,
  `tendsto_setLIntegral_truncatedSector_nhdsWithin_zero`.
- **Inscribed-disc geometry (`Complex`)**:
  `ball_mul_sin_subset_openSector`, `closedBall_mul_sin_subset_openSector`,
  `ball_mul_sin_subset_truncatedSector`, `mem_ball_mul_sin_bounds`.
- **Holomorphic radial-to-area mean-value inequalities (`Complex`)**:
  `DifferentiableOn.norm_sq_le_inv_pi_mul_sq_lintegral_ball_of_ball_subset`,
  `DifferentiableOn.rpow_half_setLIntegral_Ioi_le_truncatedSector_sharp`,
  `DifferentiableOn.rpow_half_setLIntegral_Ioi_le_truncatedSector`,
  `DifferentiableOn.rpow_half_lintegral_posMulHaar_le_openSector_sharp`,
  `DifferentiableOn.rpow_half_lintegral_posMulHaar_le_openSector`,
  `sectorMeanValue_exp_neg_truncated_witness`, `sectorMeanValue_mul_exp_neg_witness`.
-/

public section

open Filter Set Real
open scoped ENNReal Topology

/-! ### Monotone exhaustion limits and radial cube-inverse integral -/

namespace MeasureTheory

private lemma tendsto_setLIntegral_nhdsWithin_zero_of_antitone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : ℝ → Set α} {S : Set α} (g : α → ℝ≥0∞)
    (hanti : Antitone s) (hsub : ∀ ε > 0, s ε ⊆ S)
    (hunion : (⋃ n : ℕ, s (1 / ((n : ℝ) + 1))) = S) :
    Tendsto (fun ε : ℝ ↦ ∫⁻ x in s ε, g x ∂μ) (𝓝[>] 0) (𝓝 (∫⁻ x in S, g x ∂μ)) := by
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ s (1 / ((n : ℝ) + 1))) := fun m n ↦
    ⟨max m n,
      hanti (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left m n)),
      hanti (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right m n))⟩
  have hsup : ∫⁻ x in S, g x ∂μ = ⨆ n : ℕ, ∫⁻ x in s (1 / ((n : ℝ) + 1)), g x ∂μ := by
    rw [← hunion, setLIntegral_iUnion_of_directed g hdir]
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hsup, lt_iSup_iff] at hb
    obtain ⟨n, hn⟩ := hb
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] with ε hε
    exact hn.trans_le (lintegral_mono_set (hanti hε.2.le))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (lintegral_mono_set (hsub ε hε)).trans_lt hb

/-- Monotone exhaustion of `posMulHaar` on `(ε, ∞)` as `ε → 0⁺`. -/
theorem tendsto_setLIntegral_posMulHaar_Ioi_nhdsWithin_zero (g : ℝ → ℝ≥0∞) :
    Tendsto (fun ε : ℝ ↦ ∫⁻ t in Set.Ioi ε, g t ∂posMulHaar)
      (𝓝[>] 0) (𝓝 (∫⁻ t, g t ∂posMulHaar)) := by
  have hIoi : ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂posMulHaar = ∫⁻ t, g t ∂posMulHaar := by
    rw [setLIntegral_posMulHaar measurableSet_Ioi, Set.inter_self, lintegral_posMulHaar]
  rw [← hIoi]
  refine tendsto_setLIntegral_nhdsWithin_zero_of_antitone g
    (fun _ _ h ↦ Set.Ioi_subset_Ioi h) (fun _ hε ↦ Set.Ioi_subset_Ioi hε.le) ?_
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ioi]
  exact ⟨fun ⟨_, hn⟩ ↦ lt_trans (by positivity) hn, fun ht ↦ exists_nat_one_div_lt ht⟩

/-- Exact Lebesgue integral of `t⁻³` over the symmetric multiplicative interval
`(r / (1 + s), r / (1 - s))` for `r > 0` and `s ∈ (0, 1)`. -/
theorem setLIntegral_Ioo_inv_pow_three {r s : ℝ} (hr : 0 < r) (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ t in Set.Ioo (r / (1 + s)) (r / (1 - s)), ENNReal.ofReal ((t ^ 3)⁻¹) ∂volume =
      ENNReal.ofReal (2 * s / r ^ 2) := by
  set a : ℝ := r / (1 + s)
  set b : ℝ := r / (1 - s)
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have ha : 0 < a := div_pos hr h1p
  have hab : a ≤ b := div_le_div_of_nonneg_left hr.le h1m (by linarith)
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ 3)⁻¹) (Set.Icc a b) :=
    (continuousOn_pow 3).inv₀ fun t ht ↦ pow_ne_zero 3 (lt_of_lt_of_le ha ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ 3)⁻¹) (Set.Ioc a b) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] (fun t : ℝ ↦ (t ^ 3)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (pow_nonneg (lt_trans ha ht.1).le 3)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -(2 * x ^ 2)⁻¹) ((t ^ 3)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (2 : ℝ) using 1; ring
    convert (hinner.inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0))).neg using 1
    field_simp [ht0]; ring
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint)]
  congr 1; dsimp only [a, b]; field_simp [hr.ne', h1p.ne', h1m.ne']; ring

end MeasureTheory

/-! ### Polar disintegration and monotone exhaustion on complex sectors -/

namespace Complex

open MeasureTheory

private lemma polarCoord_symm_eq_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma mem_truncatedSector_polarCoord_symm_iff {α δ : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    Complex.polarCoord.symm p ∈ truncatedSector α δ ↔
      p ∈ Set.Ioi δ ×ˢ Set.Ioo (-α) α := by
  have hp_inv := Complex.polarCoord.right_inv hp
  rw [Complex.polarCoord_apply] at hp_inv
  have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := congr_arg Prod.fst hp_inv
  have harg : (Complex.polarCoord.symm p).arg = p.2 := congr_arg Prod.snd hp_inv
  have hne : Complex.polarCoord.symm p ≠ 0 := by rw [← norm_pos_iff, hnorm]; exact hp.1
  simp only [mem_truncatedSector_iff, mem_openSector_iff, hnorm, harg, hne, ne_eq,
    not_false_eq_true, true_and, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, abs_lt]

/-- Polar disintegration of a weighted Lebesgue integral over a truncated complex sector
`truncatedSector α δ` into an iterated integral over angles `(-α, α)` and radii `(δ, ∞)` against
`posMulHaar`. -/
theorem setLIntegral_truncatedSector_mul_inv_norm_sq {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi) (hδ : 0 ≤ δ)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z in truncatedSector α δ, g z * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume =
      ∫⁻ s in Set.Ioo (-α) α,
        ∫⁻ t in Set.Ioi δ, g ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
          ∂posMulHaar ∂volume := by
  rcases hα0.eq_or_lt with rfl | _
  · have hsec : truncatedSector 0 δ = ∅ := by
      ext z
      simp only [mem_truncatedSector_iff, mem_openSector_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_lt]
      exact fun _ _ ↦ abs_nonneg z.arg
    rw [hsec, setLIntegral_empty, neg_zero, Set.Ioo_self, setLIntegral_empty]
  · set Q : Set (ℝ × ℝ) := Set.Ioi δ ×ˢ Set.Ioo (-α) α
    have hQ_sub : Q ⊆ polarCoord.target :=
      Set.prod_mono (Set.Ioi_subset_Ioi hδ) (Set.Ioo_subset_Ioo (neg_le_neg hα) hα)
    have hQ_meas : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioo
    have hT_meas : MeasurableSet polarCoord.target := measurableSet_Ioi.prod measurableSet_Ioo
    have h1 : ∫⁻ z in truncatedSector α δ, g z * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume =
        ∫⁻ p in Q, g (Complex.polarCoord.symm p) * ENNReal.ofReal p.1⁻¹ ∂volume := by
      rw [← lintegral_indicator (measurableSet_truncatedSector α δ),
        ← Complex.lintegral_comp_polarCoord_symm,
        ← lintegral_indicator hT_meas, ← lintegral_indicator hQ_meas]
      congr 1; ext p
      by_cases hpQ : p ∈ Q
      · have hpT : p ∈ polarCoord.target := hQ_sub hpQ
        have hp_sec : Complex.polarCoord.symm p ∈ truncatedSector α δ :=
          (mem_truncatedSector_polarCoord_symm_iff hpT).mpr hpQ
        have ht : 0 < p.1 := hpT.1
        rw [Set.indicator_of_mem hpT, Set.indicator_of_mem hpQ, Set.indicator_of_mem hp_sec,
          smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos ht, mul_left_comm,
          ← ENNReal.ofReal_mul ht.le]
        congr 2; field_simp [ht.ne']
      · rw [Set.indicator_of_notMem hpQ]
        by_cases hpT : p ∈ polarCoord.target
        · have hp_not : Complex.polarCoord.symm p ∉ truncatedSector α δ :=
            mt (mem_truncatedSector_polarCoord_symm_iff hpT).mp hpQ
          rw [Set.indicator_of_mem hpT, Set.indicator_of_notMem hp_not, smul_zero]
        · rw [Set.indicator_of_notMem hpT]
    have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
        g (Complex.polarCoord.symm p) * ENNReal.ofReal p.1⁻¹) := by
      have hpc : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        have hEq : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
            fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
          funext polarCoord_symm_eq_mul_exp
        rw [hEq]; fun_prop
      exact (hg.comp hpc).mul (by fun_prop)
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
    rw [h1, hvol, ← Measure.prod_restrict, lintegral_prod_symm _ hmeas_prod.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [lintegral_posMulHaar_Ioi_eq_setLIntegral hδ]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [polarCoord_symm_eq_mul_exp]

/-- Polar disintegration of a weighted Lebesgue integral over a truncated complex sector
`truncatedSector α δ` for a function `g` that is `AEMeasurable` on `truncatedSector α δ`. -/
theorem setLIntegral_truncatedSector_mul_inv_norm_sq_ae {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi) (hδ : 0 ≤ δ)
    {g : ℂ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (truncatedSector α δ))) :
    ∫⁻ z in truncatedSector α δ, g z * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume =
      ∫⁻ s in Set.Ioo (-α) α,
        ∫⁻ t in Set.Ioi δ, g ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
          ∂posMulHaar ∂volume := by
  let g' : ℂ → ℝ≥0∞ := hg.mk g
  have hae : g =ᵐ[volume.restrict (truncatedSector α δ)] g' := hg.ae_eq_mk
  have hlhs : ∫⁻ z in truncatedSector α δ, g z * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume =
      ∫⁻ z in truncatedSector α δ, g' z * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume :=
    lintegral_congr_ae (by filter_upwards [hae] with z hz; rw [hz])
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hae
  have hN_zero : ∫⁻ s in Set.Ioo (-α) α,
      ∫⁻ t in Set.Ioi δ, N.indicator (fun _ ↦ (1 : ℝ≥0∞))
        ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ∂posMulHaar ∂volume = 0 := by
    rw [← setLIntegral_truncatedSector_mul_inv_norm_sq hα0 hα hδ _
      (measurable_const.indicator hN_meas)]
    refine (lintegral_eq_zero_iff ((measurable_const.indicator hN_meas).mul (by fun_prop))).mpr ?_
    have hnot : ∀ᵐ z ∂volume.restrict (truncatedSector α δ), z ∉ N := by
      simp only [ae_iff, not_not]; exact hN_null
    filter_upwards [hnot] with z hz
    simp [Set.indicator_of_notMem hz]
  have houter_meas : Measurable (fun s : ℝ ↦
      ∫⁻ t in Set.Ioi δ, N.indicator (fun _ ↦ (1 : ℝ≥0∞))
        ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ∂posMulHaar) :=
    ((measurable_const.indicator hN_meas).comp (show Measurable (fun p : ℝ × ℝ ↦
      (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)) by fun_prop)).lintegral_prod_right'
      (ν := posMulHaar.restrict (Set.Ioi δ))
  have hinner_zero := (lintegral_eq_zero_iff houter_meas).mp hN_zero
  rw [hlhs, setLIntegral_truncatedSector_mul_inv_norm_sq hα0 hα hδ g' hg.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [hinner_zero] with s hs
  have hts_zero := (lintegral_eq_zero_iff
    ((measurable_const.indicator hN_meas).comp (by fun_prop))).mp hs
  refine lintegral_congr_ae ?_
  filter_upwards [hts_zero] with t ht
  by_contra hne
  have hmem : (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ∈ N := hN_sub (Ne.symm hne)
  simp only [Function.comp_apply, Pi.zero_apply, Set.indicator_of_mem hmem] at ht
  exact one_ne_zero ht

private lemma truncatedSector_zero_eq_openSector (α : ℝ) :
    truncatedSector α 0 = openSector α := by
  ext z
  simp only [mem_truncatedSector_iff, mem_openSector_iff, norm_pos_iff, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- Polar disintegration of a weighted Lebesgue integral over an open complex sector `openSector α`
into an iterated integral over angles `(-α, α)` and radii `(0, ∞)` against `posMulHaar`. -/
theorem setLIntegral_openSector_mul_inv_norm_sq {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z in openSector α, g z * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume =
      ∫⁻ s in Set.Ioo (-α) α,
        ∫⁻ t, g ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ∂posMulHaar ∂volume := by
  rw [← truncatedSector_zero_eq_openSector α,
    setLIntegral_truncatedSector_mul_inv_norm_sq hα0 hα le_rfl g hg]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [setLIntegral_posMulHaar measurableSet_Ioi, Set.inter_self, lintegral_posMulHaar]

/-- Polar disintegration of a weighted Lebesgue integral over an open complex sector `openSector α`
for a function `g` that is `AEMeasurable` on `openSector α`. -/
theorem setLIntegral_openSector_mul_inv_norm_sq_ae {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi)
    {g : ℂ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (openSector α))) :
    ∫⁻ z in openSector α, g z * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume =
      ∫⁻ s in Set.Ioo (-α) α,
        ∫⁻ t, g ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ∂posMulHaar ∂volume := by
  rw [← truncatedSector_zero_eq_openSector α] at hg ⊢
  rw [setLIntegral_truncatedSector_mul_inv_norm_sq_ae hα0 hα le_rfl hg]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [setLIntegral_posMulHaar measurableSet_Ioi, Set.inter_self, lintegral_posMulHaar]

/-- Monotone exhaustion of a Lebesgue integral over `truncatedSector α δ` as `δ → 0⁺`. -/
theorem tendsto_setLIntegral_truncatedSector_nhdsWithin_zero (α : ℝ) (g : ℂ → ℝ≥0∞) :
    Tendsto (fun δ : ℝ ↦ ∫⁻ z in truncatedSector α δ, g z ∂volume)
      (𝓝[>] 0) (𝓝 (∫⁻ z in openSector α, g z ∂volume)) := by
  refine tendsto_setLIntegral_nhdsWithin_zero_of_antitone g
    (fun _ _ h ↦ truncatedSector_anti h) (fun _ _ ↦ truncatedSector_subset_openSector _ _) ?_
  ext z
  simp only [Set.mem_iUnion, mem_truncatedSector_iff]
  refine ⟨fun ⟨_, hz⟩ ↦ hz.2, fun hz ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (mem_openSector_iff.mp hz).1)
  exact ⟨n, hn, hz⟩

/-! ### Inscribed-disc geometry on open and truncated sectors -/

section InscribedDiscGeometry

private lemma sin_mem_Ioo_of_mem_Ioo_pi_div_two {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) :
    0 < Real.sin α ∧ Real.sin α < 1 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos]), by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hα⟩

/-- The open disc `Metric.ball (t : ℂ) (t * Real.sin α)` centered at `t > 0` is inscribed inside
`openSector α` for `0 < α < π / 2`. -/
theorem ball_mul_sin_subset_openSector {α t : ℝ}
    (hα0 : 0 < α) (hα : α < Real.pi / 2) (ht : 0 < t) :
    Metric.ball (t : ℂ) (t * Real.sin α) ⊆ openSector α := by
  intro z hz
  obtain ⟨hsin0, hsin1⟩ := sin_mem_Ioo_of_mem_Ioo_pi_div_two hα0 hα
  have hcos0 : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hre_pos : 0 < z.re := by
    have h1 : |z.re - t| ≤ ‖z - (t : ℂ)‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (t : ℂ))
    nlinarith [neg_le_abs (z.re - t)]
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hre_pos
  have hball_sq : (z.re - t) ^ 2 + z.im ^ 2 < (t * Real.sin α) ^ 2 := by
    have hnorm_sq : ‖z - (t : ℂ)‖ ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    rw [← hnorm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg (z - (t : ℂ)), mul_pos ht hsin0]) hz
  have hsin_sq : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  have hkey : z.re ^ 2 * Real.sin α ^ 2 - z.im ^ 2 * Real.cos α ^ 2 =
      (z.re - t * Real.cos α ^ 2) ^ 2 +
        Real.cos α ^ 2 * ((t * Real.sin α) ^ 2 - ((z.re - t) ^ 2 + z.im ^ 2)) := by
    rw [mul_pow, hsin_sq]; ring
  have hstrict : 0 < z.re ^ 2 * Real.sin α ^ 2 - z.im ^ 2 * Real.cos α ^ 2 := by
    rw [hkey]
    linarith [sq_nonneg (z.re - t * Real.cos α ^ 2),
      mul_pos (sq_pos_of_pos hcos0) (sub_pos.mpr hball_sq)]
  have hnorm_sq_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcos_sq : (‖z‖ * Real.cos α) ^ 2 < z.re ^ 2 := by
    rw [mul_pow, hnorm_sq_z]; nlinarith [hsin_sq, hstrict]
  have hcos_arg : Real.cos α < Real.cos |z.arg| := by
    rw [Real.cos_abs, Complex.cos_arg hne, lt_div_iff₀ (norm_pos_iff.mpr hne), mul_comm]
    nlinarith [norm_nonneg z, hcos0, hre_pos]
  rw [mem_openSector_iff]
  refine ⟨hne, ?_⟩
  by_contra hle
  push Not at hle
  exact not_le.mpr hcos_arg
    (Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (Complex.abs_arg_le_pi z) hle)

/-- Any closed disc `Metric.closedBall (t : ℂ) r` with `r < t * Real.sin α` lies inside
`openSector α` for `0 < α < π / 2` and `t > 0`. -/
theorem closedBall_mul_sin_subset_openSector {α t : ℝ}
    (hα0 : 0 < α) (hα : α < Real.pi / 2) (ht : 0 < t)
    {r : ℝ} (hr : r < t * Real.sin α) :
    Metric.closedBall (t : ℂ) r ⊆ openSector α :=
  (Metric.closedBall_subset_ball hr).trans (ball_mul_sin_subset_openSector hα0 hα ht)

/-- For `0 ≤ ε < t` and `0 < α < π / 2`, the inscribed open disc
`Metric.ball (t : ℂ) (t * Real.sin α)` lies inside the truncated sector
`truncatedSector α (ε * (1 - Real.sin α))`. -/
theorem ball_mul_sin_subset_truncatedSector {α ε t : ℝ}
    (hα0 : 0 < α) (hα : α < Real.pi / 2) (hε : 0 ≤ ε) (ht : ε < t) :
    Metric.ball (t : ℂ) (t * Real.sin α) ⊆ truncatedSector α (ε * (1 - Real.sin α)) := by
  have ht0 : 0 < t := hε.trans_lt ht
  obtain ⟨_, hsin1⟩ := sin_mem_Ioo_of_mem_Ioo_pi_div_two hα0 hα
  intro z hz
  rw [mem_truncatedSector_iff]
  refine ⟨?_, ball_mul_sin_subset_openSector hα0 hα ht0 hz⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hrev : t - ‖z‖ ≤ ‖z - (t : ℂ)‖ := by
    have h1 := norm_sub_norm_le (t : ℂ) z
    rw [norm_real, Real.norm_of_nonneg ht0.le, norm_sub_rev] at h1
    exact h1
  nlinarith [sub_pos.mpr hsin1]

/-- Two-sided radial comparison for points in the inscribed disc
`Metric.ball (t : ℂ) (t * Real.sin α)` with `0 < α < π / 2` and `t > 0`. -/
theorem mem_ball_mul_sin_bounds {α t : ℝ}
    (hα0 : 0 < α) (hα : α < Real.pi / 2) (ht : 0 < t)
    {z : ℂ} (hz : z ∈ Metric.ball (t : ℂ) (t * Real.sin α)) :
    ‖z‖ / (1 + Real.sin α) < t ∧ t < ‖z‖ / (1 - Real.sin α) := by
  obtain ⟨hsin0, hsin1⟩ := sin_mem_Ioo_of_mem_Ioo_pi_div_two hα0 hα
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  constructor
  · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + Real.sin α)]
    have h1 := norm_add_le (z - (t : ℂ)) (t : ℂ)
    rw [sub_add_cancel, norm_real, Real.norm_of_nonneg ht.le] at h1
    nlinarith
  · rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - Real.sin α)]
    have h1 := norm_sub_norm_le (t : ℂ) z
    rw [norm_real, Real.norm_of_nonneg ht.le, norm_sub_rev] at h1
    nlinarith

end InscribedDiscGeometry

/-! ### Sharp radial-to-area holomorphic mean-value inequalities on sectors -/

section SectorMeanValue

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **$L^2$ disc mean-value bound on an open disc**: if `h : ℂ → X` is complex differentiable on
`U` containing the open ball `Metric.ball c r` (`r > 0`), then
`‖h c‖² ≤ (π r²)⁻¹ ∫_{B(c, r)} ‖h z‖² dA(z)`. -/
theorem DifferentiableOn.norm_sq_le_inv_pi_mul_sq_lintegral_ball_of_ball_subset
    {U : Set ℂ} {h : ℂ → X} (hh : DifferentiableOn ℂ h U)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball c r ⊆ U) :
    ENNReal.ofReal (‖h c‖ ^ 2) ≤
      ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) *
        ∫⁻ z in Metric.ball c r, ENNReal.ofReal (‖h z‖ ^ 2) ∂volume := by
  set I : ℝ≥0∞ := ∫⁻ z in Metric.ball c r, ENNReal.ofReal (‖h z‖ ^ 2) ∂volume
  by_cases hI : I = ⊤
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  · let ρ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hρ_tendsto : Tendsto ρ atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp; ring_nf
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    have hreal : Tendsto (fun n : ℕ ↦ (Real.pi * (ρ n * r) ^ 2)⁻¹) atTop
        (𝓝 ((Real.pi * r ^ 2)⁻¹)) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.pi * (ρ n * r) ^ 2) atTop
          (𝓝 (Real.pi * (1 * r) ^ 2)) :=
        ((hρ_tendsto.mul_const r).pow 2).const_mul Real.pi
      rw [one_mul] at h1
      exact h1.inv₀ (by positivity)
    have hcoeff_tendsto := ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal) (Or.inr hI)
    refine ge_of_tendsto hcoeff_tendsto (Eventually.of_forall fun n ↦ ?_)
    have hρ0 : 0 < ρ n := by
      dsimp only [ρ]
      rw [sub_pos, div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hρ1 : ρ n < 1 := sub_lt_self 1 (by positivity)
    have hcl_sub : Metric.closedBall c (ρ n * r) ⊆ U :=
      (Metric.closedBall_subset_ball (mul_lt_of_lt_one_left hr hρ1)).trans hsub
    have hstep :=
      DifferentiableOn.norm_sq_le_inv_pi_mul_sq_lintegral_ball hh (mul_pos hρ0 hr) hcl_sub
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (lintegral_mono_set (Metric.ball_subset_ball (mul_le_of_le_one_left hr.le hρ1.le))) zero_le)

private lemma setLIntegral_Ioi_sq_le_truncatedSector_sharp
    {α ε : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) (hε : 0 < ε)
    {h : ℂ → X} (hh : DifferentiableOn ℂ h (openSector α)) :
    ∫⁻ t in Set.Ioi ε, ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume ≤
      ENNReal.ofReal (2 / (Real.pi * Real.sin α)) *
        ∫⁻ z in truncatedSector α (ε * (1 - Real.sin α)),
          ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume := by
  obtain ⟨hsin0, hsin1⟩ := sin_mem_Ioo_of_mem_Ioo_pi_div_two hα0 hα
  set S : Set ℂ := truncatedSector α (ε * (1 - Real.sin α))
  set A : Set (ℝ × ℂ) := {p : ℝ × ℂ | ‖p.2 - (p.1 : ℂ)‖ < p.1 * Real.sin α}
  have hA_open : IsOpen A :=
    isOpen_lt ((continuous_snd.sub (Complex.continuous_ofReal.comp continuous_fst)).norm)
      (continuous_fst.mul continuous_const)
  let F : ℝ → ℂ → ℝ≥0∞ := fun t z ↦
    A.indicator (fun p ↦ ENNReal.ofReal (‖h p.2‖ ^ 2) * ENNReal.ofReal ((p.1 ^ 3)⁻¹)) (t, z)
  have hF_meas : AEMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioi ε)).prod (volume.restrict S)) := by
    have hh_cont : ContinuousOn (fun z : ℂ ↦ ENNReal.ofReal (‖h z‖ ^ 2)) S :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((hh.continuousOn.mono (truncatedSector_subset_openSector _ _)).norm).pow 2)
    have h2 : AEMeasurable (fun p : ℝ × ℂ ↦ ENNReal.ofReal (‖h p.2‖ ^ 2))
        ((volume.restrict (Set.Ioi ε)).prod (volume.restrict S)) :=
      (hh_cont.aemeasurable (measurableSet_truncatedSector _ _)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have h1 : Measurable (fun p : ℝ × ℂ ↦ ENNReal.ofReal ((p.1 ^ 3)⁻¹)) := by fun_prop
    exact (h2.mul h1.aemeasurable).indicator hA_open.measurableSet
  have hpt : ∀ t ∈ Set.Ioi ε,
      ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ≤
        ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) * ∫⁻ z in S, F t z ∂volume := by
    intro t ht
    have ht0 : 0 < t := hε.trans ht
    have hdisc := DifferentiableOn.norm_sq_le_inv_pi_mul_sq_lintegral_ball_of_ball_subset hh
      (mul_pos ht0 hsin0) (ball_mul_sin_subset_openSector hα0 hα ht0)
    have hcoeff : ENNReal.ofReal ((Real.pi * (t * Real.sin α) ^ 2)⁻¹) * ENNReal.ofReal t⁻¹ =
        ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) * ENNReal.ofReal ((t ^ 3)⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [Real.pi_ne_zero, ht0.ne', hsin0.ne']
    have hint_eq :
        (∫⁻ z in Metric.ball (t : ℂ) (t * Real.sin α), ENNReal.ofReal (‖h z‖ ^ 2) ∂volume) *
          ENNReal.ofReal ((t ^ 3)⁻¹) = ∫⁻ z in S, F t z ∂volume := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← Set.inter_eq_left.mpr (ball_mul_sin_subset_truncatedSector hα0 hα hε.le ht),
        ← setLIntegral_indicator measurableSet_ball]
      refine setLIntegral_congr_fun (measurableSet_truncatedSector _ _) fun z _ ↦ ?_
      dsimp only [F]
      have hmem : (t, z) ∈ A ↔ z ∈ Metric.ball (t : ℂ) (t * Real.sin α) := by
        simp only [A, Set.mem_ofPred_eq, Metric.mem_ball, Complex.dist_eq]
      by_cases hz : z ∈ Metric.ball (t : ℂ) (t * Real.sin α)
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    calc ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹
        ≤ (ENNReal.ofReal ((Real.pi * (t * Real.sin α) ^ 2)⁻¹) *
            ∫⁻ z in Metric.ball (t : ℂ) (t * Real.sin α), ENNReal.ofReal (‖h z‖ ^ 2) ∂volume) *
            ENNReal.ofReal t⁻¹ := mul_le_mul_of_nonneg_right hdisc zero_le
      _ = (ENNReal.ofReal ((Real.pi * (t * Real.sin α) ^ 2)⁻¹) * ENNReal.ofReal t⁻¹) *
            ∫⁻ z in Metric.ball (t : ℂ) (t * Real.sin α), ENNReal.ofReal (‖h z‖ ^ 2) ∂volume := by
            ac_rfl
      _ = ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) *
            ((∫⁻ z in Metric.ball (t : ℂ) (t * Real.sin α), ENNReal.ofReal (‖h z‖ ^ 2) ∂volume) *
              ENNReal.ofReal ((t ^ 3)⁻¹)) := by rw [hcoeff]; ac_rfl
      _ = ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) * ∫⁻ z in S, F t z ∂volume := by
            rw [hint_eq]
  have hinner_le : ∀ z ∈ S,
      ∫⁻ t in Set.Ioi ε, F t z ∂volume ≤
        ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal (2 * Real.sin α / ‖z‖ ^ 2) := by
    intro z hz
    have hznorm : 0 < ‖z‖ :=
      norm_pos_iff.mpr (mem_openSector_iff.mp (mem_truncatedSector_iff.mp hz).2).1
    set I : Set ℝ := Set.Ioo (‖z‖ / (1 + Real.sin α)) (‖z‖ / (1 - Real.sin α))
    calc ∫⁻ t in Set.Ioi ε, F t z ∂volume
        ≤ ∫⁻ t in Set.Ioi ε,
            I.indicator (fun t ↦ ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((t ^ 3)⁻¹)) t
              ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
          dsimp only [F]
          by_cases htz : (t, z) ∈ A
          · have hball : z ∈ Metric.ball (t : ℂ) (t * Real.sin α) := by
              simpa only [A, Set.mem_ofPred_eq, Metric.mem_ball, Complex.dist_eq] using htz
            rw [Set.indicator_of_mem htz,
              Set.indicator_of_mem (mem_ball_mul_sin_bounds hα0 hα (hε.trans ht) hball)]
          · rw [Set.indicator_of_notMem htz]; exact bot_le
      _ ≤ ∫⁻ t, I.indicator (fun t ↦ ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((t ^ 3)⁻¹)) t
            ∂volume := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (‖h z‖ ^ 2) * ∫⁻ t in I, ENNReal.ofReal ((t ^ 3)⁻¹) ∂volume := by
          rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal (2 * Real.sin α / ‖z‖ ^ 2) := by
          rw [setLIntegral_Ioo_inv_pow_three hznorm hsin0 hsin1]
  have hconst_merge :
      ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) * ENNReal.ofReal (2 * Real.sin α) =
        ENNReal.ofReal (2 / (Real.pi * Real.sin α)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hsin0.ne']
  calc ∫⁻ t in Set.Ioi ε, ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume
      ≤ ∫⁻ t in Set.Ioi ε,
          ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) * ∫⁻ z in S, F t z ∂volume ∂volume :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
    _ = ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) *
          ∫⁻ t in Set.Ioi ε, ∫⁻ z in S, F t z ∂volume ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) *
          ∫⁻ z in S, ∫⁻ t in Set.Ioi ε, F t z ∂volume ∂volume := by
        rw [lintegral_lintegral_swap hF_meas]
    _ ≤ ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) *
          ∫⁻ z in S, ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal (2 * Real.sin α / ‖z‖ ^ 2)
            ∂volume :=
        mul_le_mul_of_nonneg_left
          (setLIntegral_mono_ae' (measurableSet_truncatedSector _ _) (ae_of_all _ hinner_le))
          zero_le
    _ = ENNReal.ofReal ((Real.pi * Real.sin α ^ 2)⁻¹) *
          (ENNReal.ofReal (2 * Real.sin α) *
            ∫⁻ z in S, ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) := by
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun (measurableSet_truncatedSector _ _) fun z _ ↦ ?_
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]; ac_rfl
    _ = ENNReal.ofReal (2 / (Real.pi * Real.sin α)) *
          ∫⁻ z in S, ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume := by
        rw [← mul_assoc, hconst_merge]

/-- **Sharp truncated radial-to-area holomorphic mean-value inequality**: for any Banach-valued
holomorphic function `h : ℂ → X` on `openSector α` (`0 < α < π / 2`) and `ε > 0`, the weighted
radial $L^2(\mathrm{d}t/t)$ norm on `(ε, ∞)` is controlled by the area $L^2(|z|^{-2}\mathrm{d}A)$
norm on `truncatedSector α (ε * (1 - sin α))` with sharp constant `√(2 / (π sin α))`. -/
theorem DifferentiableOn.rpow_half_setLIntegral_Ioi_le_truncatedSector_sharp
    {α ε : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) (hε : 0 < ε)
    {h : ℂ → X} (hh : DifferentiableOn ℂ h (openSector α)) :
    (∫⁻ t in Set.Ioi ε, ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (2 / (Real.pi * Real.sin α))) *
        (∫⁻ z in truncatedSector α (ε * (1 - Real.sin α)),
          ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨hsin0, _⟩ := sin_mem_Ioo_of_mem_Ioo_pi_div_two hα0 hα
  have hsq := setLIntegral_Ioi_sq_le_truncatedSector_sharp hα0 hα hε hh
  calc (∫⁻ t in Set.Ioi ε, ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (2 / (Real.pi * Real.sin α)) *
          ∫⁻ z in truncatedSector α (ε * (1 - Real.sin α)),
            ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by positivity)
    _ = ENNReal.ofReal (2 / (Real.pi * Real.sin α)) ^ (1 / 2 : ℝ) *
          (∫⁻ z in truncatedSector α (ε * (1 - Real.sin α)),
            ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt (2 / (Real.pi * Real.sin α))) *
          (∫⁻ z in truncatedSector α (ε * (1 - Real.sin α)),
            ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ^ (1 / 2 : ℝ) := by
        congr 1
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          one_div]

private lemma sqrt_two_div_le_two_div_sqrt (c : ℝ) :
    Real.sqrt (2 / c) ≤ 2 / Real.sqrt c := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg c)

/-- Truncated radial-to-area holomorphic mean-value inequality with constant `2 / √(π sin α)`. -/
theorem DifferentiableOn.rpow_half_setLIntegral_Ioi_le_truncatedSector
    {α ε : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) (hε : 0 < ε)
    {h : ℂ → X} (hh : DifferentiableOn ℂ h (openSector α)) :
    (∫⁻ t in Set.Ioi ε, ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 / Real.sqrt (Real.pi * Real.sin α)) *
        (∫⁻ z in truncatedSector α (ε * (1 - Real.sin α)),
          ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ^ (1 / 2 : ℝ) :=
  (DifferentiableOn.rpow_half_setLIntegral_Ioi_le_truncatedSector_sharp hα0 hα hε hh).trans
    (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (sqrt_two_div_le_two_div_sqrt (Real.pi * Real.sin α))) zero_le)

/-- **Sharp radial-to-area holomorphic mean-value inequality on `openSector α`**: for any
Banach-valued holomorphic function `h : ℂ → X` on `openSector α` (`0 < α < π / 2`), the
`posMulHaar` $L^2$-norm of `h` on `(0, ∞)` is bounded by `√(2 / (π sin α))` times its area
$L^2(|z|^{-2}\mathrm{d}A)$ norm on `openSector α`. -/
theorem DifferentiableOn.rpow_half_lintegral_posMulHaar_le_openSector_sharp
    {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    {h : ℂ → X} (hh : DifferentiableOn ℂ h (openSector α)) :
    (∫⁻ t, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (2 / (Real.pi * Real.sin α))) *
        (∫⁻ z in openSector α,
          ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ^ (1 / 2 : ℝ) := by
  have htend : Tendsto
      (fun ε : ℝ ↦ (∫⁻ t in Set.Ioi ε, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 ((∫⁻ t, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ))) :=
    (ENNReal.continuous_rpow_const.continuousAt.tendsto).comp
      (tendsto_setLIntegral_posMulHaar_Ioi_nhdsWithin_zero fun t ↦ ENNReal.ofReal (‖h t‖ ^ 2))
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [lintegral_posMulHaar_Ioi_eq_setLIntegral hε.le]
  refine (DifferentiableOn.rpow_half_setLIntegral_Ioi_le_truncatedSector_sharp
    hα0 hα hε hh).trans ?_
  gcongr
  exact truncatedSector_subset_openSector _ _

/-- Radial-to-area holomorphic mean-value inequality on `openSector α` with constant
`2 / √(π sin α)`. -/
theorem DifferentiableOn.rpow_half_lintegral_posMulHaar_le_openSector
    {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    {h : ℂ → X} (hh : DifferentiableOn ℂ h (openSector α)) :
    (∫⁻ t, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 / Real.sqrt (Real.pi * Real.sin α)) *
        (∫⁻ z in openSector α,
          ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ^ (1 / 2 : ℝ) :=
  (DifferentiableOn.rpow_half_lintegral_posMulHaar_le_openSector_sharp hα0 hα hh).trans
    (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (sqrt_two_div_le_two_div_sqrt (Real.pi * Real.sin α))) zero_le)

end SectorMeanValue

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma re_ofReal_mul_exp_mul_I (t s : ℝ) :
    ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)).re = t * Real.cos s := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]

private lemma cos_ge_half_of_mem_Ioo_pi_div_four {s : ℝ}
    (hs : s ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    (1 / 2 : ℝ) ≤ Real.cos s := by
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos s := by
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith [Real.pi_pos])
      (abs_lt.mpr hs).le
  rw [Real.cos_pi_div_four] at h1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- Non-vacuity witness for the truncated sector mean-value inequality: for `h z = exp (-z)` on
`openSector (π / 4)` with `ε = 1`, both the radial integral on `(1, ∞)` and the weighted area
integral on `truncatedSector (π / 4) (1 - sin (π / 4))` are strictly positive and finite. -/
theorem sectorMeanValue_exp_neg_truncated_witness :
    let h : ℂ → ℂ := fun z ↦ Complex.exp (-z)
    let δ : ℝ := 1 * (1 - Real.sin (Real.pi / 4))
    (0 < ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume ∧
      ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume < ⊤) ∧
    (0 < ∫⁻ z in truncatedSector (Real.pi / 4) δ,
        ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume ∧
      ∫⁻ z in truncatedSector (Real.pi / 4) δ,
        ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume < ⊤) := by
  intro h δ
  have hα0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hα : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [one_mul, sub_pos, Real.sin_pi_div_four]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hI_pos : 0 < ∫⁻ t in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume := by
    have hlow : ENNReal.ofReal (Real.exp (-4) * 2⁻¹) * volume (Set.Ioo (1 : ℝ) 2) ≤
        ∫⁻ t in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [h]
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_natCast_mul,
          Nat.cast_ofNat]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2]))
        (inv_anti₀ (lt_trans zero_lt_one ht.1) ht.2.le) (by norm_num) (Real.exp_nonneg _)
    have hpos : 0 < ENNReal.ofReal (Real.exp (-4) * 2⁻¹) * volume (Set.Ioo (1 : ℝ) 2) := by
      rw [Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact hpos.trans_le (hlow.trans (lintegral_mono_set fun _ ht ↦ ht.1))
  have hJ_lt : ∫⁻ z in truncatedSector (Real.pi / 4) δ,
      ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume < ⊤ := by
    rw [setLIntegral_truncatedSector_mul_inv_norm_sq hα0.le (by linarith [Real.pi_pos]) hδ_pos.le
      _ (by dsimp only [h]; fun_prop)]
    have hinner : ∀ s ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
        ∫⁻ t in Set.Ioi δ, ENNReal.ofReal (‖h ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ^ 2)
          ∂posMulHaar ≤ ENNReal.ofReal δ⁻¹ := by
      intro s hs
      have hcos := cos_ge_half_of_mem_Ioo_pi_div_four hs
      rw [lintegral_posMulHaar_Ioi_eq_setLIntegral hδ_pos.le]
      calc ∫⁻ t in Set.Ioi δ,
            ENNReal.ofReal (‖h ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ^ 2) *
              ENNReal.ofReal t⁻¹ ∂volume
          ≤ ∫⁻ t in Set.Ioi δ, ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal δ⁻¹ ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
            have ht0 : 0 < t := hδ_pos.trans ht
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
              (ENNReal.ofReal_le_ofReal (inv_anti₀ hδ_pos ht.le))
            dsimp only [h]
            rw [Complex.norm_exp, Complex.neg_re, re_ofReal_mul_exp_mul_I, ← Real.exp_natCast_mul,
              Nat.cast_ofNat]
            exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂volume) *
              ENNReal.ofReal δ⁻¹ := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_of_nonneg_right
              (lintegral_mono_set (Set.Ioi_subset_Ioi hδ_pos.le)) zero_le
        _ = ENNReal.ofReal δ⁻¹ := by
            have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi (0 : ℝ)) volume := by
              simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
            rw [← ofReal_integral_eq_lintegral_ofReal hint
                (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
              integral_exp_neg_Ioi_zero, ENNReal.ofReal_one, one_mul]
    calc ∫⁻ s in Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
          ∫⁻ t in Set.Ioi δ,
            ENNReal.ofReal (‖h ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ^ 2) ∂posMulHaar
          ∂volume
        ≤ ENNReal.ofReal δ⁻¹ * volume (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hinner)
      _ < ⊤ := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hh : DifferentiableOn ℂ h (openSector (Real.pi / 4)) :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
  have hineq := setLIntegral_Ioi_sq_le_truncatedSector_sharp hα0 hα zero_lt_one hh
  have hI_lt := hineq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ_lt)
  have hJ_pos : 0 < ∫⁻ z in truncatedSector (Real.pi / 4) δ,
      ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume := by
    by_contra h0
    have hzero : ∫⁻ z in truncatedSector (Real.pi / 4) δ,
        ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume = 0 :=
      le_antisymm (not_lt.mp h0) zero_le
    rw [hzero, mul_zero] at hineq
    exact not_le.mpr hI_pos hineq
  exact ⟨⟨hI_pos, hI_lt⟩, ⟨hJ_pos, hJ_lt⟩⟩

/-- Non-vacuity witness for the full `posMulHaar`-to-`openSector` mean-value inequality: for
`h z = z * exp (-z)` on `openSector (π / 4)`, both the `posMulHaar` integral on `(0, ∞)` and the
weighted area integral on `openSector (π / 4)` are strictly positive and finite. -/
theorem sectorMeanValue_mul_exp_neg_witness :
    let h : ℂ → ℂ := fun z ↦ z * Complex.exp (-z)
    (0 < ∫⁻ t, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar ∧
      ∫⁻ t, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar < ⊤) ∧
    (0 < ∫⁻ z in openSector (Real.pi / 4),
        ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume ∧
      ∫⁻ z in openSector (Real.pi / 4),
        ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume < ⊤) := by
  intro h
  have hα0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hα : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hI_pos : 0 < ∫⁻ t, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar := by
    rw [lintegral_posMulHaar]
    have hlow : ENNReal.ofReal (Real.exp (-4)) * volume (Set.Ioo (1 : ℝ) 2) ≤
        ∫⁻ t in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (‖h t‖ ^ 2) * ENNReal.ofReal t⁻¹ ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [h]
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
      have hsimp : t ^ 2 * Real.exp (2 * -t) * t⁻¹ = t * Real.exp (-2 * t) := by
        field_simp [ht0.ne']
      rw [hsimp]
      calc Real.exp (-4) = 1 * Real.exp (-4) := (one_mul _).symm
        _ ≤ t * Real.exp (-2 * t) :=
          mul_le_mul ht.1.le (Real.exp_le_exp.mpr (by linarith [ht.2])) (Real.exp_nonneg _) ht0.le
    have hpos : 0 < ENNReal.ofReal (Real.exp (-4)) * volume (Set.Ioo (1 : ℝ) 2) := by
      rw [Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact hpos.trans_le (hlow.trans (lintegral_mono_set fun _ ht ↦ lt_trans zero_lt_one ht.1))
  have hJ_lt : ∫⁻ z in openSector (Real.pi / 4),
      ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume < ⊤ := by
    rw [setLIntegral_openSector_mul_inv_norm_sq hα0.le (by linarith [Real.pi_pos])
      _ (by dsimp only [h]; fun_prop)]
    have hinner : ∀ s ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
        ∫⁻ t, ENNReal.ofReal (‖h ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ^ 2)
          ∂posMulHaar ≤ ENNReal.ofReal 4 := by
      intro s hs
      have hcos := cos_ge_half_of_mem_Ioo_pi_div_four hs
      rw [lintegral_posMulHaar]
      calc ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (‖h ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ^ 2) *
              ENNReal.ofReal t⁻¹ ∂volume
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-(1 / 2 : ℝ) * t)) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
            have ht0 : 0 < t := ht
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [h]
            have hnorm_ray : ‖(t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)‖ = t := by
              rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le, Complex.norm_exp_ofReal_mul_I,
                mul_one]
            rw [norm_mul, hnorm_ray, Complex.norm_exp, Complex.neg_re, re_ofReal_mul_exp_mul_I,
              mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
            have hsimp : t ^ 2 * Real.exp (2 * -(t * Real.cos s)) * t⁻¹ =
                t * Real.exp (-(2 * Real.cos s * t)) := by
              field_simp [ht0.ne']
            rw [hsimp]
            calc t * Real.exp (-(2 * Real.cos s * t))
                ≤ (2 * Real.exp ((1 / 2 : ℝ) * t)) * Real.exp (-t) :=
                  mul_le_mul (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * t)])
                    (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (by positivity)
              _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = ENNReal.ofReal 4 := by
            have hint : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * t))
                (Set.Ioi (0 : ℝ)) volume :=
              (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul 2
            rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
              integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
            congr 1; norm_num
    calc ∫⁻ s in Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
          ∫⁻ t, ENNReal.ofReal (‖h ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ^ 2) ∂posMulHaar
          ∂volume
        ≤ ENNReal.ofReal 4 * volume (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hinner)
      _ < ⊤ := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hh : DifferentiableOn ℂ h (openSector (Real.pi / 4)) :=
    (differentiable_id.mul (Complex.differentiable_exp.comp differentiable_neg)).differentiableOn
  have hineq := DifferentiableOn.rpow_half_lintegral_posMulHaar_le_openSector_sharp hα0 hα hh
  have hI_lt : ∫⁻ t, ENNReal.ofReal (‖h t‖ ^ 2) ∂posMulHaar < ⊤ := by
    have hlt_half := hineq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hJ_lt.ne))
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt_half
    exact lt_irrefl ⊤ hlt_half
  have hJ_pos : 0 < ∫⁻ z in openSector (Real.pi / 4),
      ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume := by
    by_contra h0
    have hzero : ∫⁻ z in openSector (Real.pi / 4),
        ENNReal.ofReal (‖h z‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume = 0 :=
      le_antisymm (not_lt.mp h0) zero_le
    rw [hzero, ENNReal.zero_rpow_of_pos (by positivity), mul_zero] at hineq
    exact not_le.mpr (ENNReal.rpow_pos_of_nonneg hI_pos (by positivity)) hineq
  exact ⟨⟨hI_pos, hI_lt⟩, ⟨hJ_pos, hJ_lt⟩⟩

end Witnesses

end Complex
