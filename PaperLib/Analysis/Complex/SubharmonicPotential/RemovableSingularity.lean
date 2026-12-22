module

public import PaperLib.Analysis.Complex.SubharmonicPotential.Basic

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Ransford Boundary Integrability, Removable Singularities, and Sharpness Witnesses

Establishes two foundational theorems of planar subharmonic potential theory together with sharp
positive, negative, and boundary-radius examples:

1. **Ransford Corollary 2.5.2 (finite boundary deficit and circle integrability)**: on a connected
   open subset `D ⊆ ℂ`, if `u : ℂ → EReal` is subharmonic and not identically `⊥` on `D`, then on
   every closed disc `closedBall w ρ ⊆ D` (`0 < ρ`), the circle deficit integral
   `∫⁻ θ in Ioc 0 (2π), ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal` is finite,
   `⊥ < u (w + circleMap 0 ρ θ)` almost everywhere on `Ioc 0 (2π)`,
   `θ ↦ (u (w + circleMap 0 ρ θ)).toReal` is Lebesgue integrable on `Ioc 0 (2π)`, and `u w` is
   bounded above by the circle average of `(u ·).toReal`.
2. **Removable singularities for bounded-above subharmonic and log-subharmonic functions**: if
   `z₀ ∈ U` (`U ⊆ ℂ` open) and `u` is subharmonic on `U \ {z₀}` and bounded above on a punctured
   neighborhood of `z₀`, then `Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))` is subharmonic on
   `U`; the multiplicative corollary holds for `Complex.IsLogSubharmonicOn`.
3. **Positive, negative, and boundary-radius witnesses**: `z ↦ ‖z‖ ^ 2` (log-subharmonic vanishing
   at `0`), `z ↦ 1 - ‖z‖ ^ 2` (not log-subharmonic on `ball 0 1`), `z ↦ ENNReal.log (ofReal ‖z‖)`
   vs totalized `Real.log ‖z‖`, and circle deficit finiteness at `ρ > 0` through the pole `0` vs
   divergence at `ρ = 0`.

## Main declarations

* `Complex.IsPlurisubharmonicOn.circle_deficit_lt_top`,
  `Complex.IsPlurisubharmonicOn.circle_deficit_lt_top_of_sphere`,
  `Complex.IsPlurisubharmonicOn.ae_bot_lt_circle`,
  `Complex.IsPlurisubharmonicOn.circle_integrableOn_toReal`,
  `Complex.IsPlurisubharmonicOn.le_circleAverage_toReal`: Ransford Corollary 2.5.2 on closed discs
  in connected open planar domains.
* `Complex.IsPlurisubharmonicOn.update_limsup_punctured`,
  `Complex.IsLogSubharmonicOn.update_limsup_punctured`: isolated removable singularity theorems for
  subharmonic and logarithmically subharmonic functions bounded above near the puncture.
* `Complex.isLogSubharmonicOn_norm_sq`, `Complex.not_isLogSubharmonicOn_one_sub_norm_sq`,
  `Complex.isPlurisubharmonicOn_log_norm_univ`,
  `Complex.not_isPlurisubharmonicOn_coe_real_log_norm`,
  `Complex.isPlurisubharmonicOn_coe_real_log_norm_punctured`,
  `Complex.circle_deficit_log_norm_lt_top_of_pos`, `Complex.circle_deficit_log_norm_zero_eq_top`:
  positive, negative, and boundary-radius sharpness witnesses.

## References

* Yuerang Li, Zipeng Wang, *On the converse of the Shimorin--Peláez--Rättyä--Wick theorem*,
  arXiv:2604.10464 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### Ransford Corollary 2.5.2: circle deficit finiteness and `toReal` integrability -/

section CircleIntegrability

private lemma w_add_circleMap_zero_eq (w : ℂ) (ρ θ : ℝ) :
    w + circleMap 0 ρ θ = circleMap w ρ θ := by
  simp [circleMap]

private lemma periodic_lintegral_Ioc_add (f : ℝ → ℝ≥0∞)
    (hf : Function.Periodic f (2 * Real.pi)) (η : ℝ) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), f (θ + η)) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let S : Setoid ℝ := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi))
  have hrel : ∀ a b : ℝ, S a b → f a = f b := by
    intro a b hab
    have hab' : (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) := Quotient.sound hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab'
    obtain ⟨k, hk⟩ := hab'
    have hba : b = a + k • (2 * Real.pi) := by linarith [hk.symm]
    exact hba ▸ (hf.zsmul k a).symm
  let g : AddCircle (2 * Real.pi) → ℝ≥0∞ := Quotient.lift f hrel
  have hg_add : ∀ θ : ℝ, g ((θ : AddCircle (2 * Real.pi)) + (η : AddCircle (2 * Real.pi))) =
      f (θ + η) := fun θ ↦ by
    change g (((θ + η : ℝ) : AddCircle (2 * Real.pi))) = f (θ + η)
    rfl
  have hg_mk : ∀ θ : ℝ, g (θ : AddCircle (2 * Real.pi)) = f θ := fun _ ↦ rfl
  have h1 : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), f (θ + η)) =
      ∫⁻ b : AddCircle (2 * Real.pi), g (b + (η : AddCircle (2 * Real.pi))) := by
    simpa only [zero_add, hg_add] using
      AddCircle.lintegral_preimage (2 * Real.pi) 0
        (fun b : AddCircle (2 * Real.pi) ↦ g (b + (η : AddCircle (2 * Real.pi))))
  have h2 : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ) =
      ∫⁻ b : AddCircle (2 * Real.pi), g b := by
    simpa only [zero_add, hg_mk] using AddCircle.lintegral_preimage (2 * Real.pi) 0 g
  rw [h1, h2, lintegral_add_right_eq_self]

private lemma exists_real_upper_bound_of_usc_compact {K : Set ℂ} (hK : IsCompact K)
    {u : ℂ → EReal} (hu_top : ∀ z ∈ K, u z < ⊤) (hu_usc : UpperSemicontinuousOn u K) :
    ∃ M : ℝ, ∀ z ∈ K, u z ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hu_usc.exists_isMaxOn hne hK
    have hmax_le : ∀ z ∈ K, u z ≤ u x₀ := isMaxOn_iff.1 hmax
    rcases eq_bot_or_bot_lt (u x₀) with hbot | hbot
    · exact ⟨0, fun z hz ↦ (hmax_le z hz).trans (hbot.trans_le (by simp))⟩
    · lift u x₀ to ℝ using ⟨(hu_top x₀ hx₀).ne, hbot.ne'⟩ with r
      exact ⟨r, hmax_le⟩

private lemma lowerSemicontinuous_toENNReal_coe_sub_on_sphere {u : ℂ → EReal} {U : Set ℂ}
    (hu_usc : UpperSemicontinuousOn u U) {w : ℂ} {ρ : ℝ} (hsph : sphere w ρ ⊆ U) (M : ℝ) :
    LowerSemicontinuous fun ζ : sphere w ρ ↦ ((M : EReal) - u ζ.val).toENNReal := by
  have hu_sub : UpperSemicontinuous fun ζ : sphere w ρ ↦ u ζ.val :=
    upperSemicontinuous_restrict_iff.2 (hu_usc.mono hsph)
  refine lowerSemicontinuous_iff_isOpen_preimage.2 fun a ↦ ?_
  have hpre : (fun ζ : sphere w ρ ↦ ((M : EReal) - u ζ.val).toENNReal) ⁻¹' Ioi a =
      (fun ζ : sphere w ρ ↦ u ζ.val) ⁻¹' Iio ((M : EReal) - (a : EReal)) := by
    ext ζ
    simp only [mem_preimage, mem_Ioi, mem_Iio, ← not_le, EReal.toENNReal_le_iff,
      EReal.coe_sub_le_comm]
  exact hpre ▸ hu_sub.isOpen_preimage _

private lemma coe_le_sub_to_le_coe_sub {a : EReal} {M g : ℝ} (ha_top : a < ⊤)
    (h : (g : EReal) ≤ (M : EReal) - a) : a ≤ ((M - g : ℝ) : EReal) := by
  rcases eq_bot_or_bot_lt a with rfl | ha_bot
  · exact bot_le
  · lift a to ℝ using ⟨ha_top.ne, ha_bot.ne'⟩ with ra
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma exists_baire_sphere_approx {u : ℂ → EReal} {U : Set ℂ}
    (hu_top : ∀ z ∈ U, u z < ⊤) (hu_usc : UpperSemicontinuousOn u U) {w : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hsph : sphere w ρ ⊆ U) {M : ℝ} (hM : ∀ ζ ∈ sphere w ρ, u ζ ≤ (M : EReal)) :
    ∃ G : ℕ → ℂ → ℝ,
      (∀ k, ContinuousOn (G k) (sphere w ρ)) ∧
      (∀ k, ∀ ζ ∈ sphere w ρ, 0 ≤ G k ζ) ∧
      (∀ k, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G k (w + circleMap 0 ρ θ))) =
        ENNReal.ofReal (2 * Real.pi * Real.circleAverage (G k) w ρ)) ∧
      (∀ k, ∀ ζ ∈ sphere w ρ, u ζ ≤ ((M - G k ζ : ℝ) : EReal)) ∧
      ((∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal) =
        ⨆ k : ℕ, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (G k (w + circleMap 0 ρ θ))) := by
  classical
  obtain ⟨g, hg_mono, hg_sup⟩ := (lowerSemicontinuous_toENNReal_coe_sub_on_sphere hu_usc hsph
    M).exists_boundedContinuous_monotone_iSup_eq
  set G : ℕ → ℂ → ℝ := fun k ζ ↦
    if hζ : ζ ∈ sphere w ρ then ((g k ⟨ζ, hζ⟩ : ℝ≥0) : ℝ) else 0
  have hG_mem : ∀ k {ζ : ℂ} (hζ : ζ ∈ sphere w ρ), G k ζ = ((g k ⟨ζ, hζ⟩ : ℝ≥0) : ℝ) := by
    intro k ζ hζ
    dsimp only [G]
    exact dite_eq_left hζ
  have hG_cont : ∀ k, ContinuousOn (G k) (sphere w ρ) := fun k ↦ by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hres : (sphere w ρ).domRestrict (G k) = fun ζ : sphere w ρ ↦ ((g k ζ : ℝ≥0) : ℝ) := by
      ext ζ
      exact hG_mem k ζ.property
    exact hres ▸ NNReal.continuous_coe.comp (g k).continuous
  have hG_nn : ∀ k, ∀ ζ ∈ sphere w ρ, 0 ≤ G k ζ := fun k ζ hζ ↦ by
    rw [hG_mem k hζ]; exact NNReal.coe_nonneg _
  have hofReal_G : ∀ k {ζ : ℂ} (hζ : ζ ∈ sphere w ρ),
      ENNReal.ofReal (G k ζ) = ((g k ⟨ζ, hζ⟩ : ℝ≥0) : ℝ≥0∞) := fun k {ζ} hζ ↦ by
    rw [hG_mem k hζ, ENNReal.ofReal_coe_nnreal]
  have hG_sup : ∀ θ : ℝ, ⨆ k : ℕ, ENNReal.ofReal (G k (w + circleMap 0 ρ θ)) =
      ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal := fun θ ↦ by
    have hθ : w + circleMap 0 ρ θ ∈ sphere w ρ :=
      w_add_circleMap_zero_eq w ρ θ ▸ circleMap_mem_sphere w hρ.le θ
    have heq : (fun k ↦ ENNReal.ofReal (G k (w + circleMap 0 ρ θ))) =
        fun k ↦ ((g k ⟨w + circleMap 0 ρ θ, hθ⟩ : ℝ≥0) : ℝ≥0∞) :=
      funext fun k ↦ hofReal_G k hθ
    rw [heq, hg_sup ⟨w + circleMap 0 ρ θ, hθ⟩]
  refine ⟨G, hG_cont, hG_nn, ?_, ?_, ?_⟩
  · intro k
    have hG_ci : CircleIntegrable (G k) w ρ :=
      ((hG_cont k).mono (by rw [abs_of_pos hρ])).circleIntegrable'
    have heq : 2 * Real.pi * Real.circleAverage (G k) w ρ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), G k (circleMap w ρ θ) := by
      rw [Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [heq, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hG_ci.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦
          hG_nn k _ (circleMap_mem_sphere w hρ.le θ))]
    simp_rw [w_add_circleMap_zero_eq]
  · intro k ζ hζ
    have hle_sup : ((g k ⟨ζ, hζ⟩ : ℝ≥0) : ℝ≥0∞) ≤ ((M : EReal) - u ζ).toENNReal :=
      (le_iSup (fun n ↦ ((g n ⟨ζ, hζ⟩ : ℝ≥0) : ℝ≥0∞)) k).trans_eq (hg_sup ⟨ζ, hζ⟩)
    have hgk_le : (G k ζ : EReal) ≤ (M : EReal) - u ζ := by
      have h3 := EReal.coe_ennreal_le_coe_ennreal_iff.2 hle_sup
      have hnn : (0 : EReal) ≤ (M : EReal) - u ζ :=
        EReal.sub_nonneg (.inl (EReal.coe_ne_top M)) (.inl (EReal.coe_ne_bot M)) |>.2 (hM ζ hζ)
      rwa [EReal.coe_nnreal_eq_coe_real, ← hG_mem k hζ, EReal.coe_toENNReal hnn] at h3
    exact coe_le_sub_to_le_coe_sub (hu_top ζ (hsph hζ)) hgk_le
  · have hγ_cont : Continuous fun θ : ℝ ↦ w + circleMap 0 ρ θ :=
      continuous_const.add (continuous_circleMap 0 ρ)
    have hmeas : ∀ k : ℕ, Measurable fun θ : ℝ ↦ ENNReal.ofReal (G k (w + circleMap 0 ρ θ)) :=
      fun k ↦ ENNReal.continuous_ofReal.measurable.comp
        ((hG_cont k).comp_continuous hγ_cont fun θ ↦
          w_add_circleMap_zero_eq w ρ θ ▸ circleMap_mem_sphere w hρ.le θ).measurable
    have hmono : Monotone fun k (θ : ℝ) ↦ ENNReal.ofReal (G k (w + circleMap 0 ρ θ)) := by
      intro m n hmn θ
      dsimp only
      have hθ : w + circleMap 0 ρ θ ∈ sphere w ρ :=
        w_add_circleMap_zero_eq w ρ θ ▸ circleMap_mem_sphere w hρ.le θ
      rw [hofReal_G m hθ, hofReal_G n hθ]
      exact hg_mono hmn ⟨w + circleMap 0 ρ θ, hθ⟩
    rw [← lintegral_iSup hmeas hmono]
    exact setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ (hG_sup θ).symm

private lemma planarPoissonIntegral_coe_sub {G : ℂ → ℝ} {w c : ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hG_cont : ContinuousOn G (sphere w ρ)) (hc : c ∈ ball w ρ) :
    TauCeti.planarPoissonIntegral (fun ζ ↦ M - G ζ) w ρ c =
      M - TauCeti.planarPoissonIntegral G w ρ c := by
  have hc_abs : c ∈ ball w |ρ| := by rwa [abs_of_pos hρ]
  have hc_not_sph : c ∉ sphere w |ρ| := Set.disjoint_right.mp sphere_disjoint_ball hc_abs
  have hG_abs : ContinuousOn G (sphere w |ρ|) := by rwa [abs_of_pos hρ]
  have hnegG_ci : CircleIntegrable ((-1 : ℝ) • G) w ρ := (hG_abs.const_smul (-1)).circleIntegrable'
  have hfn : (fun ζ ↦ M - G ζ) = (fun _ ↦ M) + ((-1 : ℝ) • G) := by
    ext ζ; simp [sub_eq_add_neg]
  rw [hfn, TauCeti.planarPoissonIntegral_add continuousOn_const.circleIntegrable'
    hnegG_ci hc_not_sph, TauCeti.planarPoissonIntegral_const hc_abs,
    TauCeti.planarPoissonIntegral_smul, smul_eq_mul]
  ring

private lemma circle_deficit_eq_top_imp_eq_bot_ball {u : ℂ → EReal} {U : Set ℂ}
    (hu : IsPlurisubharmonicOn u U) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall w ρ ⊆ U) {M : ℝ} (hM : ∀ ζ ∈ sphere w ρ, u ζ ≤ (M : EReal))
    (hinf : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal) = ⊤) :
    ∀ z ∈ ball w ρ, u z = ⊥ := by
  obtain ⟨G, hG_cont, hG_nonneg, hG_lint, hφ_bd, hG_mct⟩ :=
    exists_baire_sphere_approx hu.1 hu.upperSemicontinuousOn hρ
      (sphere_subset_closedBall.trans hball) hM
  have hG_abs : ∀ k, ContinuousOn (G k) (sphere w |ρ|) := fun k ↦ by
    rw [abs_of_pos hρ]; exact hG_cont k
  have hP_le : ∀ k, ∀ z ∈ ball w ρ,
      u z ≤ ((M - TauCeti.planarPoissonIntegral (G k) w ρ z : ℝ) : EReal) := fun k z hz ↦ by
    have hle := hu.le_planarPoissonIntegral (g := fun ζ ↦ M - G k ζ) hρ hball
      (continuousOn_const.sub (hG_cont k)) (hφ_bd k) z hz
    rwa [planarPoissonIntegral_coe_sub hρ (hG_cont k) hz] at hle
  have hP_lower : ∀ z ∈ ball w ρ,
      ∃ c > 0, ∀ k, c * Real.circleAverage (G k) w ρ ≤
        TauCeti.planarPoissonIntegral (G k) w ρ z := by
    intro z hz
    have hz_norm : ‖z - w‖ < ρ := mem_ball_iff_norm.1 hz
    let c : ℝ := (ρ - ‖z - w‖) / (ρ + ‖z - w‖)
    have hc_pos : 0 < c := div_pos (sub_pos.2 hz_norm) (by linarith [norm_nonneg (z - w)])
    refine ⟨c, hc_pos, fun k ↦ ?_⟩
    have hz_abs : z ∈ ball w |ρ| := by rwa [abs_of_pos hρ]
    have hK_cont : ContinuousOn (poissonKernel w z) (sphere w |ρ|) :=
      TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball hz_abs)
    have h_mono : Real.circleAverage (c • G k) w ρ ≤
        Real.circleAverage (poissonKernel w z • G k) w ρ := by
      refine Real.circleAverage_mono ((hG_abs k).const_smul c).circleIntegrable'
        ((hG_abs k).circleIntegrable'.continuousOn_smul hK_cont)
        fun ζ hζ ↦ ?_
      rw [abs_of_pos hρ] at hζ
      have hζ_norm : ‖ζ - w‖ = ρ := mem_sphere_iff_norm.1 hζ
      have hdist_pos : 0 < ‖ζ - z‖ := by
        have htri := norm_sub_norm_le (ζ - w) (z - w)
        rw [sub_sub_sub_cancel_right, hζ_norm] at htri
        linarith
      have hdist_le : ‖ζ - z‖ ≤ ρ + ‖z - w‖ := by
        calc ‖ζ - z‖ = ‖(ζ - w) - (z - w)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖ζ - w‖ + ‖z - w‖ := norm_sub_le _ _
          _ = ρ + ‖z - w‖ := by rw [hζ_norm]
      have hK_ge : c ≤ poissonKernel w z ζ := by
        rw [poissonKernel_def, sub_sub_sub_cancel_right, hζ_norm,
          show c = (ρ ^ 2 - ‖z - w‖ ^ 2) / (ρ + ‖z - w‖) ^ 2 by
            dsimp [c]
            have hadd : ρ + ‖z - w‖ ≠ 0 := by linarith [norm_nonneg (z - w)]
            field_simp [hadd]; ring]
        refine div_le_div_of_nonneg_left (sub_nonneg.2 (by gcongr)) (by positivity) ?_
        exact pow_le_pow_left₀ hdist_pos.le hdist_le 2
      exact mul_le_mul_of_nonneg_right hK_ge (hG_nonneg k ζ hζ)
    rwa [Real.circleAverage_smul, smul_eq_mul, ← TauCeti.planarPoissonIntegral_def] at h_mono
  have hsup_avg : (⨆ k : ℕ, ENNReal.ofReal (2 * Real.pi * Real.circleAverage (G k) w ρ)) = ⊤ := by
    simp_rw [← hG_lint, ← hG_mct, hinf]
  intro z hz
  by_contra hz_ne_bot
  have hz_bot : ⊥ < u z := bot_lt_iff_ne_bot.2 hz_ne_bot
  lift u z to ℝ using ⟨(hu.lt_top (hball (ball_subset_closedBall hz))).ne, hz_bot.ne'⟩ with rz hrz
  obtain ⟨c, hc_pos, hc_le⟩ := hP_lower z hz
  have hbdd : ∀ k, ENNReal.ofReal (2 * Real.pi * Real.circleAverage (G k) w ρ) ≤
      ENNReal.ofReal (2 * Real.pi * ((M - rz) / c)) := fun k ↦ by
    have h1 : rz ≤ M - TauCeti.planarPoissonIntegral (G k) w ρ z :=
      EReal.coe_le_coe_iff.1 (hrz.trans_le (hP_le k z hz))
    have h3 : Real.circleAverage (G k) w ρ ≤ (M - rz) / c :=
      (le_div_iff₀' hc_pos).2 (by linarith [hc_le k])
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 Real.two_pi_pos.le)
  exact ENNReal.ofReal_ne_top (top_le_iff.1 (hsup_avg ▸ iSup_le hbdd))

private lemma exists_angle_mem_Ioc_circleMap {c y : ℂ} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ sphere c R) :
    ∃ θ₀ ∈ Ioc (0 : ℝ) (2 * Real.pi), c + circleMap 0 R θ₀ = y := by
  have hy' : y ∈ sphere c |R| := by rwa [abs_of_pos hR]
  rw [← image_circleMap_Ioc c R] at hy'
  obtain ⟨θ₀, hθ₀, hmap⟩ := hy'
  exact ⟨θ₀, hθ₀, (w_add_circleMap_zero_eq c R θ₀).trans hmap⟩

private lemma measurable_circle_eval {u : ℂ → EReal} {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu_usc : UpperSemicontinuousOn u (closedBall w ρ)) :
    Measurable fun θ : ℝ ↦ u (w + circleMap 0 ρ θ) := by
  have hcont : Continuous fun θ : ℝ ↦
      (⟨w + circleMap 0 ρ θ, w_add_circleMap_zero_eq w ρ θ ▸
        circleMap_mem_closedBall w hρ.le θ⟩ : closedBall w ρ) :=
    Continuous.subtype_mk (continuous_const.add (continuous_circleMap 0 ρ)) _
  exact (upperSemicontinuous_restrict_iff.2 hu_usc).measurable.comp hcont.measurable

private lemma ae_circle_toReal_props {u : ℂ → EReal} {D : Set ℂ}
    (hu : IsPlurisubharmonicOn u D) {w : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hball : closedBall w ρ ⊆ D) (hM : ∀ z ∈ closedBall w ρ, u z ≤ (M : EReal))
    (hae : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)), ⊥ < u (w + circleMap 0 ρ θ)) :
    (0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
        fun θ : ℝ ↦ M - (u (w + circleMap 0 ρ θ)).toReal) ∧
      ((fun θ : ℝ ↦ ENNReal.ofReal (M - (u (w + circleMap 0 ρ θ)).toReal)) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
        fun θ : ℝ ↦ ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal) := by
  constructor
  · filter_upwards [hae] with θ hθ
    have hmem := hball (w_add_circleMap_zero_eq w ρ θ ▸ circleMap_mem_closedBall w hρ.le θ)
    have hle : ((u (w + circleMap 0 ρ θ)).toReal : EReal) ≤ (M : EReal) :=
      (EReal.coe_toReal (hu.lt_top hmem).ne hθ.ne').symm ▸
        hM _ (w_add_circleMap_zero_eq w ρ θ ▸ circleMap_mem_closedBall w hρ.le θ)
    exact sub_nonneg.2 (EReal.coe_le_coe_iff.1 hle)
  · filter_upwards [hae] with θ hθ
    have hmem := hball (w_add_circleMap_zero_eq w ρ θ ▸ circleMap_mem_closedBall w hρ.le θ)
    have hcoe : u (w + circleMap 0 ρ θ) = ((u (w + circleMap 0 ρ θ)).toReal : EReal) :=
      (EReal.coe_toReal (hu.lt_top hmem).ne hθ.ne').symm
    conv_rhs => rw [hcoe, ← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- **Ransford finite boundary deficit (sphere bound).** Let `D ⊆ ℂ` be a
connected open set and let `u : ℂ → EReal` be plurisubharmonic on `D` and not identically `⊥` on
`D`. For every closed disc `closedBall w ρ ⊆ D` (`0 < ρ`) and every real upper bound `M` of `u` on
`sphere w ρ`, the boundary deficit integral
`∫⁻ θ in Ioc 0 (2 * Real.pi), ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal` is finite. -/
theorem IsPlurisubharmonicOn.circle_deficit_lt_top_of_sphere {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D)
    {M : ℝ} (hM : ∀ ζ ∈ sphere w ρ, u ζ ≤ (M : EReal)) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal) < ⊤ := by
  by_contra! htop_le
  have hinf : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal) = ⊤ := top_le_iff.1 htop_le
  let S : Set ℂ := {z ∈ D | ∃ r > 0, ball z r ⊆ D ∧ ∀ x ∈ ball z r, u x = ⊥}
  have hwD : w ∈ D := hball (mem_closedBall_self hρ.le)
  have hwS : w ∈ S := ⟨hwD, ρ, hρ,
    ball_subset_closedBall.trans hball, circle_deficit_eq_top_imp_eq_bot_ball hu hρ hball hM hinf⟩
  have hS_open : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨_, r, hr, hrD, hbot⟩ ↦ ?_
    refine mem_of_superset (ball_mem_nhds z hr) fun y hy ↦ ?_
    have hsub : ball y (r - dist y z) ⊆ ball z r := ball_subset_ball' (by linarith)
    exact ⟨hrD hy, r - dist y z, sub_pos.2 (mem_ball.1 hy), hsub.trans hrD,
      fun x hx ↦ hbot x (hsub hx)⟩
  have hcompl_open : IsOpen (D \ S) := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hzD, hzS⟩ ↦ ?_
    obtain ⟨r, hr, hrb⟩ := nhds_basis_closedBall.mem_iff.1 (hD_open.mem_nhds hzD)
    refine mem_of_superset (ball_mem_nhds z hr) fun y hy ↦ ⟨hrb (ball_subset_closedBall hy), ?_⟩
    intro ⟨_, ε, hε, hεD, hy_bot⟩
    rcases eq_or_ne y z with rfl | hyz
    · exact hzS ⟨hzD, ε, hε, hεD, hy_bot⟩
    · let R : ℝ := dist y z
      have hR_pos : 0 < R := dist_pos.2 hyz
      have hball_zR : closedBall z R ⊆ D :=
        (closedBall_subset_closedBall (mem_ball.1 hy).le).trans hrb
      obtain ⟨M_z, hM_z⟩ := exists_real_upper_bound_of_usc_compact (isCompact_closedBall z R)
        (fun x hx ↦ hu.lt_top (hball_zR hx)) (hu.upperSemicontinuousOn.mono hball_zR)
      obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_angle_mem_Ioc_circleMap hR_pos (mem_sphere.2 rfl)
      have hcont_at : ContinuousAt (fun θ : ℝ ↦ z + circleMap 0 R θ) θ₀ :=
        (continuous_const.add (continuous_circleMap 0 R)).continuousAt
      have hball_nhds : ball y ε ∈ 𝓝 (z + circleMap 0 R θ₀) := by
        rw [hθ₀_eq]; exact ball_mem_nhds y hε
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1
        (hcont_at.preimage_mem_nhds hball_nhds)
      let δ' : ℝ := min (θ₀ / 2) (δ / 2)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hθ₀_mem.1) (half_pos hδ_pos)
      have hIoc_sub : Ioc (θ₀ - δ') θ₀ ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun θ hθ ↦
        ⟨by linarith [min_le_left (θ₀ / 2) (δ / 2), hθ₀_mem.1, hθ.1], hθ.2.trans hθ₀_mem.2⟩
      have hinf_z : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M_z : EReal) - u (z + circleMap 0 R θ)).toENNReal) = ⊤ := by
        refine top_le_iff.1 ?_
        calc (⊤ : ℝ≥0∞) = ⊤ * ENNReal.ofReal δ' :=
              (ENNReal.top_mul (ENNReal.ofReal_pos.2 hδ'_pos).ne').symm
          _ = ∫⁻ _ in Ioc (θ₀ - δ') θ₀, (⊤ : ℝ≥0∞) := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_sub_cancel]
          _ ≤ ∫⁻ θ in Ioc (θ₀ - δ') θ₀,
              ((M_z : EReal) - u (z + circleMap 0 R θ)).toENNReal := by
              refine setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ ?_
              have hdist : dist θ θ₀ < δ := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hθ.2)]
                linarith [min_le_right (θ₀ / 2) (δ / 2), hθ.1, hδ_pos]
              have hmem_y : z + circleMap 0 R θ ∈ ball y ε := hδ_ball hdist
              simp [hy_bot _ hmem_y]
          _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ((M_z : EReal) - u (z + circleMap 0 R θ)).toENNReal :=
              lintegral_mono_set hIoc_sub
      exact hzS ⟨hzD, R, hR_pos, ball_subset_closedBall.trans hball_zR,
        circle_deficit_eq_top_imp_eq_bot_ball hu hR_pos hball_zR
          (fun ζ hζ ↦ hM_z ζ (sphere_subset_closedBall hζ)) hinf_z⟩
  have hsub_S : D ⊆ S := by
    refine hD_conn.isPreconnected.subset_left_of_subset_union hS_open hcompl_open
      disjoint_sdiff_self_right (fun z hz ↦ ?_) ⟨w, hwD, hwS⟩
    classical
    exact if hzS : z ∈ S then Or.inl hzS else Or.inr ⟨hz, hzS⟩
  obtain ⟨z₀, hz₀D, hz₀_bot⟩ := hne
  obtain ⟨_, r, hr, _, hbot⟩ := hsub_S hz₀D
  exact hz₀_bot.ne' (hbot z₀ (mem_ball_self hr))

/-- **Ransford finite boundary deficit.** Under the hypotheses of
`Complex.IsPlurisubharmonicOn.circle_deficit_lt_top_of_sphere`, for every real upper bound `M` of
`u` on `closedBall w ρ`, the boundary deficit integral over `Ioc 0 (2 * Real.pi)` is finite. -/
theorem IsPlurisubharmonicOn.circle_deficit_lt_top {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D)
    {M : ℝ} (hM : ∀ z ∈ closedBall w ρ, u z ≤ (M : EReal)) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal) < ⊤ :=
  hu.circle_deficit_lt_top_of_sphere hD_open hD_conn hne hρ hball
    fun ζ hζ ↦ hM ζ (sphere_subset_closedBall hζ)

/-- **Almost-everywhere circle finiteness.** On a connected open set `D ⊆ ℂ`, if
`u : ℂ → EReal` is plurisubharmonic and not identically `⊥`, then `⊥ < u (w + circleMap 0 ρ θ)`
almost everywhere on `Ioc 0 (2 * Real.pi)` for every closed disc `closedBall w ρ ⊆ D` (`0 < ρ`). -/
theorem IsPlurisubharmonicOn.ae_bot_lt_circle {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D) :
    ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)), ⊥ < u (w + circleMap 0 ρ θ) := by
  obtain ⟨M, hM⟩ := exists_real_upper_bound_of_usc_compact (isCompact_closedBall w ρ)
    (fun z hz ↦ hu.lt_top (hball hz)) (hu.upperSemicontinuousOn.mono hball)
  have hfin := hu.circle_deficit_lt_top hD_open hD_conn hne hρ hball hM
  have hm_u := measurable_circle_eval hρ (hu.upperSemicontinuousOn.mono hball)
  have hm_def : AEMeasurable (fun θ : ℝ ↦ ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal)
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    (EReal.continuous_toENNReal.measurable.comp (measurable_const.sub hm_u)).aemeasurable
  filter_upwards [ae_lt_top' hm_def hfin.ne] with θ hθ
  refine bot_lt_iff_ne_bot.2 fun hbot ↦ ?_
  simp [hbot] at hθ

/-- **Circle `toReal` integrability.** Under the hypotheses of
`Complex.IsPlurisubharmonicOn.ae_bot_lt_circle`, `θ ↦ (u (w + circleMap 0 ρ θ)).toReal` is
Lebesgue integrable on `Ioc 0 (2 * Real.pi)`. -/
theorem IsPlurisubharmonicOn.circle_integrableOn_toReal {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D) :
    IntegrableOn (fun θ : ℝ ↦ (u (w + circleMap 0 ρ θ)).toReal)
      (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
  obtain ⟨M, hM⟩ := exists_real_upper_bound_of_usc_compact (isCompact_closedBall w ρ)
    (fun z hz ↦ hu.lt_top (hball hz)) (hu.upperSemicontinuousOn.mono hball)
  have hfin := hu.circle_deficit_lt_top hD_open hD_conn hne hρ hball hM
  have hae := hu.ae_bot_lt_circle hD_open hD_conn hne hρ hball
  obtain ⟨hae_nn, hae_eq⟩ := ae_circle_toReal_props hu hρ hball hM hae
  have hm_real : Measurable fun θ : ℝ ↦ (u (w + circleMap 0 ρ θ)).toReal :=
    (measurable_circle_eval hρ (hu.upperSemicontinuousOn.mono hball)).ereal_toReal
  have hint_diff : IntegrableOn (fun θ : ℝ ↦ M - (u (w + circleMap 0 ρ θ)).toReal)
      (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine ⟨(measurable_const.sub hm_real).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hae_nn, lintegral_congr_ae hae_eq]
    exact hfin
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact (hint_const.sub hint_diff).congr_fun (fun θ _ ↦ sub_sub_cancel M _) measurableSet_Ioc

/-- **Center-to-circle-average inequality for finite values.** Under the hypotheses of
`Complex.IsPlurisubharmonicOn.circle_integrableOn_toReal`, if `⊥ < u w`, then
`(u w).toReal ≤ Real.circleAverage (fun z ↦ (u z).toReal) w ρ`. -/
theorem IsPlurisubharmonicOn.le_circleAverage_toReal {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D)
    (hw_bot : ⊥ < u w) :
    (u w).toReal ≤ Real.circleAverage (fun z ↦ (u z).toReal) w ρ := by
  obtain ⟨M, hM⟩ := exists_real_upper_bound_of_usc_compact (isCompact_closedBall w ρ)
    (fun z hz ↦ hu.lt_top (hball hz)) (hu.upperSemicontinuousOn.mono hball)
  have hD_ρ : (fun ζ : ℂ ↦ w + ζ • (ρ : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ D := by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine hball ?_
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_left hρ.le (mem_closedBall_zero_iff.1 hζ)
  have hsmul : ∀ θ : ℝ, w + circleMap 0 1 θ • (ρ : ℂ) = w + circleMap 0 ρ θ := fun θ ↦ by
    simp only [circleMap, zero_add, smul_eq_mul, Complex.ofReal_one, one_mul]; ring
  have hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      u (w + circleMap 0 1 θ • (ρ : ℂ)) ≤ (M : EReal) := fun θ _ ↦ by
    rw [hsmul]
    exact hM _ (w_add_circleMap_zero_eq w ρ θ ▸ circleMap_mem_closedBall w hρ.le θ)
  have hdef := hu.deficit_lintegral_le (hball (mem_closedBall_self hρ.le)) hD_ρ hM_θ
  simp_rw [hsmul] at hdef
  have hae := hu.ae_bot_lt_circle hD_open hD_conn hne hρ hball
  have hint_toReal := hu.circle_integrableOn_toReal hD_open hD_conn hne hρ hball
  obtain ⟨hae_nn, hae_eq⟩ := ae_circle_toReal_props hu hρ hball hM hae
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hint_diff : Integrable (fun θ : ℝ ↦ M - (u (w + circleMap 0 ρ θ)).toReal) μ :=
    (integrableOn_const (hs := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).sub hint_toReal
  have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (u (w + circleMap 0 ρ θ)).toReal)) := by
    change (∫⁻ θ, ((M : EReal) - u (w + circleMap 0 ρ θ)).toENNReal ∂μ) = _
    rw [lintegral_congr_ae hae_eq.symm, ← ofReal_integral_eq_lintegral_ofReal hint_diff hae_nn,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hw_top := (hu.lt_top (hball (mem_closedBall_self hρ.le))).ne
  have hw_coe : u w = ((u w).toReal : EReal) := (EReal.coe_toReal hw_top hw_bot.ne').symm
  have hw_le_M : (u w).toReal ≤ M :=
    EReal.coe_le_coe_iff.1 (hw_coe ▸ hM w (mem_closedBall_self hρ.le))
  rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le)] at hdef
  conv_rhs at hdef => rw [hw_coe, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hw_le_M)).1 hdef
  have hint_toReal_int : IntervalIntegrable (fun θ : ℝ ↦ (u (w + circleMap 0 ρ θ)).toReal)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2 hint_toReal
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_toReal_int,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at hreal_le
  have havg_eq : Real.circleAverage (fun z ↦ (u z).toReal) w ρ =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (w + circleMap 0 ρ θ)).toReal := by
    simp_rw [Real.circleAverage_def, smul_eq_mul, w_add_circleMap_zero_eq]
  linarith

end CircleIntegrability

/-! ### Removable singularities for subharmonic and log-subharmonic functions -/

section RemovableSingularity

private lemma ereal_sub_coe_sub (x : EReal) (a b : ℝ) :
    x - ((a - b : ℝ) : EReal) = x - (a : EReal) + (b : EReal) := by
  induction x with
  | bot => simp
  | coe r => norm_cast; ring
  | top => rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_coe]

private lemma ball_sdiff_mem_nhdsNE (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ball z₀ r \ {z₀} ∈ 𝓝[≠] z₀ := by
  rw [sdiff_eq_compl_inter]
  exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds z₀ hr))

private lemma limsup_punctured_lt_top {u : ℂ → EReal} {z₀ : ℂ}
    (hbdd : ∃ r > 0, ∃ B : ℝ, ∀ z ∈ ball z₀ r \ {z₀}, u z ≤ (B : EReal)) :
    Filter.limsup u (𝓝[≠] z₀) < ⊤ := by
  obtain ⟨r, hr, B, hB⟩ := hbdd
  exact (limsup_le_of_le isCobounded_le_of_bot
    (eventually_of_mem (ball_sdiff_mem_nhdsNE z₀ hr) hB)).trans_lt (EReal.coe_lt_top B)

private lemma upperSemicontinuousOn_update_limsup {u : ℂ → EReal} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hu : IsPlurisubharmonicOn u (U \ {z₀})) :
    UpperSemicontinuousOn (Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))) U := by
  let uExt := Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))
  intro z hz y hy
  by_cases hzz₀ : z = z₀
  · subst hzz₀
    have hy' : Filter.limsup u (𝓝[≠] z) < y := by simpa [uExt] using hy
    obtain ⟨c, hzc, hcy⟩ := exists_between hy'
    have hev : ∀ᶠ w in 𝓝[≠] z, u w < c := eventually_lt_of_limsup_lt hzc
    rw [eventually_nhdsWithin_iff] at hev ⊢
    filter_upwards [hev] with w hw _
    by_cases hwz : w = z
    · subst hwz; simpa [uExt] using hzc.trans hcy
    · simpa [uExt, Function.update_of_ne hwz] using (hw hwz).trans hcy
  · have hz_punc : z ∈ U \ {z₀} := ⟨hz, hzz₀⟩
    have hy' : u z < y := by simpa [uExt, Function.update_of_ne hzz₀] using hy
    have hopen_punc : IsOpen (U \ {z₀}) := hU.sdiff isClosed_singleton
    have hnhds : ∀ᶠ w in 𝓝 z, u w < y := by
      have hw := hu.upperSemicontinuousOn z hz_punc y hy'
      rwa [nhdsWithin_eq_nhds.2 (hopen_punc.mem_nhds hz_punc)] at hw
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hopen_punc.mem_nhds hz_punc, hnhds] with w hw_punc hwy _
    simpa [uExt, Function.update_of_ne hw_punc.2] using hwy

private lemma log_norm_sub_div_harmonicOnNhd (z₀ : ℂ) {R : ℝ} (hR : R ≠ 0) :
    HarmonicOnNhd (fun w : ℂ ↦ Real.log (‖w - z₀‖ / (2 * R))) ({z₀} : Set ℂ)ᶜ := by
  intro w hw
  have hwa : w - z₀ ≠ 0 := sub_ne_zero.2 (by simpa using hw)
  have hsub := ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hwa).sub
    (harmonicAt_const (Real.log (2 * R)))
  have heq : (fun x : ℂ ↦ Real.log ‖x - z₀‖ - Real.log (2 * R)) =ᶠ[𝓝 w]
      fun x : ℂ ↦ Real.log (‖x - z₀‖ / (2 * R)) := by
    filter_upwards [isOpen_ne.mem_nhds (by simpa using hw : w ≠ z₀)] with x hx
    rw [Real.log_div (norm_pos_iff.2 (sub_ne_zero.2 hx)).ne' (mul_ne_zero two_ne_zero hR)]
  exact (harmonicAt_congr_nhds heq).1 hsub

private lemma limsup_sub_le_of_tendsto {V : Set ℂ} {ζ : ℂ} [NeBot (𝓝[V] ζ)]
    {u : ℂ → EReal} {L : ℂ → ℝ} {a b : ℝ}
    (hu : Filter.limsup u (𝓝[V] ζ) ≤ (a : EReal))
    (hL : Tendsto L (𝓝[V] ζ) (𝓝 b)) (hab : a - b ≤ 0) :
    Filter.limsup (fun x ↦ u x - (L x : EReal)) (𝓝[V] ζ) ≤ 0 := by
  have hlim_negL : Filter.limsup (fun x ↦ (-(L x) : EReal)) (𝓝[V] ζ) = (-(b : EReal)) := by
    have ht : Tendsto (fun x ↦ (-(L x) : EReal)) (𝓝[V] ζ) (𝓝 ((-b : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.comp continuous_neg).continuousAt.tendsto.comp hL
    simpa using ht.limsup_eq
  have hsum_eq : (fun x ↦ u x - (L x : EReal)) = u + fun x ↦ (-(L x) : EReal) :=
    funext fun x ↦ by simp only [Pi.add_apply, sub_eq_add_neg]
  rw [hsum_eq]
  have hadd_le := EReal.limsup_add_le (u := u) (v := fun x ↦ (-(L x) : EReal))
    (.inr (by rw [hlim_negL]; exact EReal.coe_ne_top _))
    (.inr (by rw [hlim_negL]; exact EReal.coe_ne_bot _))
  refine hadd_le.trans ?_
  rw [hlim_negL]
  have hle_coe : (a : EReal) + -(b : EReal) ≤ 0 := by
    rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_nonpos]
    linarith
  exact (add_le_add_left hu _).trans hle_coe

private lemma update_le_poisson_on_ball_of_notMem {u : ℂ → EReal} {U : Set ℂ} {z₀ : ℂ}
    (hu : IsPlurisubharmonicOn u (U \ {z₀})) {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : closedBall z R ⊆ U) (hz₀_not : z₀ ∉ ball z R) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere z R))
    (hbd : ∀ ζ ∈ sphere z R, Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) ζ ≤ (g ζ : EReal)) :
    Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) z ≤
      (TauCeti.planarPoissonIntegral g z R z : EReal) := by
  let uExt := Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))
  let H := TauCeti.planarPoissonIntegral g z R
  have hz_ne : z ≠ z₀ := fun h ↦ hz₀_not (h ▸ mem_ball_self hR)
  have hball_punc : ball z R ⊆ U \ {z₀} := fun w hw ↦
    ⟨hball (ball_subset_closedBall hw), fun h ↦ hz₀_not (h ▸ hw)⟩
  have hg_abs : ContinuousOn g (sphere z |R|) := by rwa [abs_of_pos hR]
  have hH_harm : HarmonicOnNhd H (ball z R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable').mono fun w hw ↦ by
      rw [mem_compl_iff, mem_sphere_iff_norm, abs_of_pos hR]
      exact (mem_ball_iff_norm.1 hw).ne
  have hdiff_psh : IsPlurisubharmonicOn (fun w ↦ u w - (H w : EReal)) (ball z R) :=
    (hu.mono hball_punc).sub_harmonicOnNhd hH_harm
  have hfr : ∀ ζ ∈ frontier (ball z R),
      Filter.limsup (fun w ↦ u w - (H w : EReal)) (𝓝[ball z R] ζ) ≤ 0 := by
    intro ζ hζ
    rw [frontier_ball z hR.ne'] at hζ
    have hζ_cl : ζ ∈ closure (ball z R) := by
      rw [closure_ball z hR.ne']; exact sphere_subset_closedBall hζ
    have : (𝓝[ball z R] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_cl
    have hζ_abs : ζ ∈ sphere z |R| := by rwa [abs_of_pos hR]
    have hlim_H : Tendsto H (𝓝[ball z R] ζ) (𝓝 (g ζ)) := by
      simpa only [abs_of_pos hR] using TauCeti.tendsto_planarPoissonIntegral hg_abs hζ_abs
    have hlim_u : Filter.limsup u (𝓝[ball z R] ζ) ≤ (g ζ : EReal) := by
      by_cases hζz₀ : ζ = z₀
      · subst hζz₀
        have hnhds_le : 𝓝[ball z R] ζ ≤ 𝓝[≠] ζ :=
          nhdsWithin_mono ζ fun w hw h ↦ hz₀_not (h ▸ hw)
        exact (limsup_le_limsup_of_le hnhds_le).trans (by simpa [uExt] using hbd ζ hζ)
      · have hζ_punc : ζ ∈ U \ {z₀} := ⟨hball (sphere_subset_closedBall hζ), hζz₀⟩
        have husc := hu.upperSemicontinuousOn.limsup_le ζ hζ_punc
        have hle1 : Filter.limsup u (𝓝[ball z R] ζ) ≤ u ζ :=
          (limsup_le_limsup_of_le (nhdsWithin_mono ζ hball_punc)).trans husc
        exact hle1.trans (by simpa [uExt, Function.update_of_ne hζz₀] using hbd ζ hζ)
    exact limsup_sub_le_of_tendsto hlim_u hlim_H (sub_self _).le
  have hle0 := hdiff_psh.le_of_forall_frontier_limsup_le isOpen_ball isBounded_ball hfr z
    (mem_ball_self hR)
  have hadd := add_le_add_left hle0 (H z : EReal)
  rw [EReal.sub_add_cancel, zero_add] at hadd
  simpa [uExt, Function.update_of_ne hz_ne] using hadd

private lemma limsup_punctured_pole_le_zero {u : ℂ → EReal} {H : ℂ → ℝ} {z z₀ : ℂ}
    {R r₀ δ₀ B ε : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) (hε : 0 < ε)
    [NeBot (𝓝[ball z R \ {z₀}] z₀)]
    (hB : ∀ w ∈ ball z₀ r₀ \ {z₀}, u w ≤ (B : EReal))
    (hδ₀_bd : ∀ ⦃x : ℂ⦄, dist x z₀ < δ₀ → dist (H x) (H z₀) < 1) :
    Filter.limsup
      (fun x ↦ u x - ((H x - ε * Real.log (‖x - z₀‖ / (2 * R)) : ℝ) : EReal))
      (𝓝[ball z R \ {z₀}] z₀) ≤ 0 := by
  let C : ℝ := B - (H z₀ - 1)
  have hbound_ev : ∀ᶠ x in 𝓝[ball z R \ {z₀}] z₀,
      u x - ((H x - ε * Real.log (‖x - z₀‖ / (2 * R)) : ℝ) : EReal) ≤
        ((C + ε * Real.log (‖x - z₀‖ / (2 * R)) : ℝ) : EReal) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds z₀ hr₀, ball_mem_nhds z₀ hδ₀] with x hxr hxδ hxV
    have hx_B : u x ≤ (B : EReal) := hB x ⟨hxr, hxV.2⟩
    have hx_H : H z₀ - 1 ≤ H x := by
      have hlt := hδ₀_bd hxδ
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.1 hlt).1]
    have hsub_le : u x - (H x : EReal) ≤ (C : EReal) := by
      dsimp only [C]
      rw [sub_eq_add_neg, EReal.coe_sub, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg]
      exact add_le_add hx_B (EReal.coe_le_coe_iff.2 (neg_le_neg hx_H))
    rw [ereal_sub_coe_sub, EReal.coe_add]
    exact add_le_add_left hsub_le _
  have hlim_bot : Tendsto
      (fun x : ℂ ↦ ((C + ε * Real.log (‖x - z₀‖ / (2 * R)) : ℝ) : EReal))
      (𝓝[ball z R \ {z₀}] z₀) (𝓝 ⊥) := by
    rw [EReal.tendsto_nhds_bot_iff_real]
    intro M
    let δ := 2 * R * Real.exp ((M - C) / ε)
    have hδ_pos : 0 < δ := by positivity
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds z₀ hδ_pos] with x hxδ hxV
    have hx_pos : 0 < ‖x - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxV.2)
    have hx_lt : ‖x - z₀‖ / (2 * R) < Real.exp ((M - C) / ε) := by
      rw [div_lt_iff₀ (by positivity)]
      simpa [δ, mul_comm (Real.exp _)] using mem_ball_iff_norm.1 hxδ
    have hlog : Real.log (‖x - z₀‖ / (2 * R)) < (M - C) / ε :=
      (Real.log_lt_log (div_pos hx_pos (by positivity)) hx_lt).trans_eq (Real.log_exp _)
    have hmul : ε * Real.log (‖x - z₀‖ / (2 * R)) < M - C := (lt_div_iff₀' hε).1 hlog
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  exact ((limsup_le_limsup hbound_ev).trans hlim_bot.limsup_eq.le).trans bot_le

private lemma update_le_poisson_on_ball_of_mem {u : ℂ → EReal} {U : Set ℂ} {z₀ : ℂ}
    (hu : IsPlurisubharmonicOn u (U \ {z₀}))
    (hbdd : ∃ r > 0, ∃ B : ℝ, ∀ w ∈ ball z₀ r \ {z₀}, u w ≤ (B : EReal))
    {z : ℂ} {R : ℝ} (hR : 0 < R) (hball : closedBall z R ⊆ U) (hz₀_in : z₀ ∈ ball z R)
    {g : ℂ → ℝ} (hg : ContinuousOn g (sphere z R))
    (hbd : ∀ ζ ∈ sphere z R, Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) ζ ≤ (g ζ : EReal)) :
    Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) z ≤
      (TauCeti.planarPoissonIntegral g z R z : EReal) := by
  let uExt := Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))
  let H := TauCeti.planarPoissonIntegral g z R
  have hg_abs : ContinuousOn g (sphere z |R|) := by rwa [abs_of_pos hR]
  have hH_harm : HarmonicOnNhd H (ball z R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable').mono fun w hw ↦ by
      rw [mem_compl_iff, mem_sphere_iff_norm, abs_of_pos hR]
      exact (mem_ball_iff_norm.1 hw).ne
  let V : Set ℂ := ball z R \ {z₀}
  have hV_open : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hV_bdd : Bornology.IsBounded V := isBounded_ball.subset sdiff_subset
  have hV_punc : V ⊆ U \ {z₀} := fun w ⟨hw1, hw2⟩ ↦ ⟨hball (ball_subset_closedBall hw1), hw2⟩
  have hV_ball : V ⊆ ball z R := sdiff_subset
  obtain ⟨r₀, hr₀, B, hB⟩ := hbdd
  have hHz₀_cont : ContinuousAt H z₀ := (hH_harm z₀ hz₀_in).1.continuousAt
  obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ := Metric.continuousAt_iff.1 hHz₀_cont 1 one_pos
  have hu_le_H : ∀ w ∈ V, u w ≤ (H w : EReal) := by
    intro w hw
    rcases eq_bot_or_bot_lt (u w) with hw_bot | hw_bot
    · simp [hw_bot]
    · have hw_top := (hu.lt_top (hV_punc hw)).ne
      lift u w to ℝ using ⟨hw_top, hw_bot.ne'⟩ with rw_real h_rw
      have hε_bound : ∀ ε : ℝ, 0 < ε → rw_real - H w + ε * Real.log (‖w - z₀‖ / (2 * R)) ≤ 0 := by
        intro ε hε
        let L : ℂ → ℝ := fun x ↦ H x - ε * Real.log (‖x - z₀‖ / (2 * R))
        have hL_harm : HarmonicOnNhd L V :=
          (hH_harm.mono hV_ball).sub
            (((log_norm_sub_div_harmonicOnNhd z₀ hR.ne').mono
              fun _ (hx : _ ∈ V) ↦ hx.2).const_smul)
        have hv_psh : IsPlurisubharmonicOn (fun x ↦ u x - (L x : EReal)) V :=
          (hu.mono hV_punc).sub_harmonicOnNhd hL_harm
        have hfr : ∀ ζ ∈ frontier V,
            Filter.limsup (fun x ↦ u x - (L x : EReal)) (𝓝[V] ζ) ≤ 0 := by
          intro ζ hζ
          have hζ_cl : ζ ∈ closedBall z R :=
            (closure_minimal (hV_ball.trans ball_subset_closedBall) isClosed_closedBall) hζ.1
          have hζ_notV : ζ ∉ V := by
            have hfrV := hζ.2; rwa [hV_open.interior_eq] at hfrV
          have : (𝓝[V] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
          by_cases hζz₀ : ζ = z₀
          · subst hζz₀
            exact limsup_punctured_pole_le_zero hR hr₀ hδ₀ hε hB hδ₀_bd
          · have hζ_sph : ζ ∈ sphere z R :=
              mem_sphere_iff_norm.2 (le_antisymm (mem_closedBall_iff_norm.1 hζ_cl) (by
                by_contra! hlt
                exact hζ_notV ⟨mem_ball_iff_norm.2 hlt, hζz₀⟩))
            have hζ_punc : ζ ∈ U \ {z₀} := ⟨hball (sphere_subset_closedBall hζ_sph), hζz₀⟩
            have hζ_abs : ζ ∈ sphere z |R| := by rwa [abs_of_pos hR]
            have hlim_H : Tendsto H (𝓝[V] ζ) (𝓝 (g ζ)) :=
              (TauCeti.tendsto_planarPoissonIntegral hg_abs hζ_abs).mono_left
                (by rw [abs_of_pos hR]; exact nhdsWithin_mono ζ hV_ball)
            have hlog_cont : ContinuousAt (fun x : ℂ ↦ ε * Real.log (‖x - z₀‖ / (2 * R))) ζ := by
              have hne : ‖ζ - z₀‖ / (2 * R) ≠ 0 :=
                div_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hζz₀)) (by positivity)
              exact ((continuous_id.sub continuous_const).norm.div_const (2 * R)).continuousAt.log
                hne |>.const_smul ε
            have ht_L : Tendsto L (𝓝[V] ζ) (𝓝 (g ζ - ε * Real.log (‖ζ - z₀‖ / (2 * R)))) :=
              hlim_H.sub (hlog_cont.tendsto.mono_left nhdsWithin_le_nhds)
            have hlim_u : Filter.limsup u (𝓝[V] ζ) ≤ (g ζ : EReal) := by
              have husc := hu.upperSemicontinuousOn.limsup_le ζ hζ_punc
              have hle1 : Filter.limsup u (𝓝[V] ζ) ≤ u ζ :=
                (limsup_le_limsup_of_le (nhdsWithin_mono ζ hV_punc)).trans husc
              exact hle1.trans (by simpa [uExt, Function.update_of_ne hζz₀] using hbd ζ hζ_sph)
            have hdist_le : ‖ζ - z₀‖ / (2 * R) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hζR : ‖ζ - z‖ = R := mem_sphere_iff_norm.1 hζ_sph
              have hz₀R : ‖z - z₀‖ < R := by rw [norm_sub_rev]; exact mem_ball_iff_norm.1 hz₀_in
              calc ‖ζ - z₀‖ = ‖(ζ - z) + (z - z₀)‖ := by ring_nf
                _ ≤ ‖ζ - z‖ + ‖z - z₀‖ := norm_add_le _ _
                _ ≤ R + R := add_le_add hζR.le hz₀R.le
                _ = 2 * R := by ring
            have hlog_nonpos : Real.log (‖ζ - z₀‖ / (2 * R)) ≤ 0 :=
              Real.log_nonpos (div_nonneg (norm_nonneg _) (by positivity)) hdist_le
            exact limsup_sub_le_of_tendsto hlim_u ht_L
              (by linarith [mul_nonpos_of_nonneg_of_nonpos hε.le hlog_nonpos])
        have hle0 := hv_psh.le_of_forall_frontier_limsup_le hV_open hV_bdd hfr w hw
        have hL_eq : L w = H w - ε * Real.log (‖w - z₀‖ / (2 * R)) := rfl
        rw [← h_rw, ← EReal.coe_sub, EReal.coe_nonpos] at hle0
        linarith
      have hcont_lin : Continuous fun ε : ℝ ↦ rw_real - H w + ε * Real.log (‖w - z₀‖ / (2 * R)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hlim0 : Tendsto (fun ε : ℝ ↦ rw_real - H w + ε * Real.log (‖w - z₀‖ / (2 * R)))
          (𝓝[>] 0) (𝓝 (rw_real - H w)) := by
        simpa using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
      have hle_rw : rw_real - H w ≤ 0 :=
        le_of_tendsto hlim0 (eventually_mem_nhdsWithin.mono fun ε hε ↦ hε_bound ε hε)
      exact EReal.coe_le_coe_iff.2 (by linarith)
  by_cases hzz₀ : z = z₀
  · subst hzz₀
    have hle_ev : ∀ᶠ w in 𝓝[≠] z, u w ≤ (H w : EReal) :=
      eventually_of_mem (ball_sdiff_mem_nhdsNE z hR) hu_le_H
    have hlim_H : Filter.limsup (fun w ↦ (H w : EReal)) (𝓝[≠] z) = (H z : EReal) := by
      have ht := (continuous_coe_real_ereal.continuousAt.comp hHz₀_cont).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
      exact ht.limsup_eq
    have hsup : Filter.limsup u (𝓝[≠] z) ≤ (H z : EReal) :=
      (limsup_le_limsup hle_ev).trans hlim_H.le
    simpa [uExt] using hsup
  · have hzV : z ∈ V := ⟨mem_ball_self hR, hzz₀⟩
    simpa [uExt, Function.update_of_ne hzz₀] using hu_le_H z hzV

private lemma update_deficit_lintegral_le_disc {u : ℂ → EReal} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hu : IsPlurisubharmonicOn u (U \ {z₀}))
    (hbdd : ∃ r > 0, ∃ B : ℝ, ∀ w ∈ ball z₀ r \ {z₀}, u w ≤ (B : EReal))
    {z : ℂ} {R : ℝ} (hR : 0 < R) (hball : closedBall z R ⊆ U) {M : ℝ}
    (hM : ∀ ζ ∈ sphere z R, Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) ζ ≤ (M : EReal)) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M : EReal) - Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))
            (z + circleMap 0 R θ)).toENNReal) ≤
      ((M : EReal) - Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) z).toENNReal := by
  set uExt := Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))
  have huExt_top : ∀ w ∈ U, uExt w < ⊤ := fun w hw ↦ by
    by_cases hwz : w = z₀
    · subst hwz; simpa [uExt] using limsup_punctured_lt_top hbdd
    · simpa [uExt, Function.update_of_ne hwz] using hu.lt_top ⟨hw, hwz⟩
  have huExt_usc : UpperSemicontinuousOn uExt U := upperSemicontinuousOn_update_limsup hU hu
  obtain ⟨G, hG_cont, _, hG_lint, hφ_bd, hG_mct⟩ :=
    exists_baire_sphere_approx huExt_top huExt_usc hR (sphere_subset_closedBall.trans hball) hM
  have huExt_le_H : ∀ k, uExt z ≤
      (TauCeti.planarPoissonIntegral (fun ζ ↦ M - G k ζ) z R z : EReal) := fun k ↦ by
    by_cases hz₀_in : z₀ ∈ ball z R
    · exact update_le_poisson_on_ball_of_mem hu hbdd hR hball hz₀_in
        (continuousOn_const.sub (hG_cont k)) (hφ_bd k)
    · exact update_le_poisson_on_ball_of_notMem hu hR hball hz₀_in
        (continuousOn_const.sub (hG_cont k)) (hφ_bd k)
  rcases eq_bot_or_bot_lt (uExt z) with hbot | hbot
  · rw [hbot]; simp
  · lift uExt z to ℝ using ⟨(huExt_top z (hball (mem_closedBall_self hR.le))).ne, hbot.ne'⟩
      with rz hrz
    have hP_center : ∀ k, TauCeti.planarPoissonIntegral (G k) z R z =
        Real.circleAverage (G k) z R := fun k ↦ by
      rw [TauCeti.planarPoissonIntegral_def]
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_of_pos hR] at hζ
      have hζ_norm : ‖ζ - z‖ = R := mem_sphere_iff_norm.1 hζ
      simp [poissonKernel_def, hζ_norm, hR.ne']
    have havg_le : ∀ k, Real.circleAverage (G k) z R ≤ M - rz := fun k ↦ by
      have hk := huExt_le_H k
      rw [planarPoissonIntegral_coe_sub hR (hG_cont k) (mem_ball_self hR), hP_center k,
        EReal.coe_le_coe_iff] at hk
      linarith
    have hlint_le : ∀ k, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G k (z + circleMap 0 R θ))) ≤
        ((M : EReal) - (rz : EReal)).toENNReal := fun k ↦ by
      rw [hG_lint k, ENNReal.ofReal_mul Real.two_pi_pos.le, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
        one_mul, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_le_ofReal (havg_le k)
    rw [hG_mct, ENNReal.mul_iSup]
    exact iSup_le hlint_le

/-- **Isolated removable singularity for bounded-above subharmonic functions.** Let `U ⊆ ℂ` be
open, `z₀ ∈ U`, and `u : ℂ → EReal` be plurisubharmonic on `U \ {z₀}` and bounded above on some
punctured ball `ball z₀ r \ {z₀}` (`0 < r`). Then
`Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))` is plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.update_limsup_punctured {u : ℂ → EReal} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hu : IsPlurisubharmonicOn u (U \ {z₀}))
    (hbdd : ∃ r > 0, ∃ B : ℝ, ∀ z ∈ ball z₀ r \ {z₀}, u z ≤ (B : EReal)) :
    IsPlurisubharmonicOn (Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))) U := by
  let uExt := Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))
  have htop : ∀ z ∈ U, uExt z < ⊤ := fun z hz ↦ by
    by_cases hzz₀ : z = z₀
    · subst hzz₀; simpa [uExt] using limsup_punctured_lt_top hbdd
    · simpa [uExt, Function.update_of_ne hzz₀] using hu.lt_top ⟨hz, hzz₀⟩
  have husc : UpperSemicontinuousOn uExt U := upperSemicontinuousOn_update_limsup hU hu
  refine ⟨htop, husc, fun z hz v hD M hM ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp only [smul_zero, add_zero, setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_mul]
  · let R : ℝ := ‖v‖
    have hR : 0 < R := norm_pos_iff.2 hv
    let η : ℝ := Complex.arg v
    have hv_polar : v = (R : ℂ) * Complex.exp (η * I) :=
      (Complex.norm_mul_exp_arg_mul_I v).symm
    have hball : closedBall z R ⊆ U := by
      intro w hw
      refine hD ⟨(w - z) / v, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div, div_le_one hR]
        exact mem_closedBall_iff_norm.1 hw
      · dsimp only
        rw [smul_eq_mul, div_mul_cancel₀ _ hv, add_sub_cancel]
    have hrot : ∀ θ : ℝ, circleMap 0 1 θ • v = circleMap 0 R (θ + η) := fun θ ↦ by
      rw [smul_eq_mul, hv_polar, circleMap_zero, circleMap_zero]
      push_cast
      rw [one_mul, add_mul, Complex.exp_add]
      ring
    have hM_sph : ∀ ζ ∈ sphere z R, uExt ζ ≤ (M : EReal) := by
      intro ζ hζ
      obtain ⟨θ₀, _, hθ₀_eq⟩ := exists_angle_mem_Ioc_circleMap hR hζ
      have hper : Function.Periodic (fun θ : ℝ ↦ uExt (z + circleMap 0 R θ)) (2 * Real.pi) :=
        fun θ ↦ by dsimp only; rw [periodic_circleMap 0 R θ]
      obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ : ∃ θ₁ ∈ Ioc (0 : ℝ) (2 * Real.pi),
          uExt (z + circleMap 0 R (θ₁ + η)) = uExt ζ := by
        obtain ⟨k, hk_mem⟩ :=
          (existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (θ₀ - η) 0).exists
        have hk_Ioc : (θ₀ - η) + k • (2 * Real.pi) ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
          simpa only [zero_add] using hk_mem
        refine ⟨(θ₀ - η) + k • (2 * Real.pi), hk_Ioc, ?_⟩
        have harg : (θ₀ - η) + k • (2 * Real.pi) + η = θ₀ + k • (2 * Real.pi) := by ring
        rw [harg]
        exact (hper.zsmul k θ₀).trans (congrArg uExt hθ₀_eq)
      rw [← hθ₁_eq, ← hrot θ₁]
      exact hM θ₁ hθ₁_mem
    have hper_def : Function.Periodic
        (fun θ : ℝ ↦ ((M : EReal) - uExt (z + circleMap 0 R θ)).toENNReal) (2 * Real.pi) :=
      fun θ ↦ by dsimp only; rw [periodic_circleMap 0 R θ]
    have hlint_eq : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - uExt (z + circleMap 0 1 θ • v)).toENNReal) =
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M : EReal) - uExt (z + circleMap 0 R θ)).toENNReal := by
      simp_rw [hrot]
      exact periodic_lintegral_Ioc_add _ hper_def η
    rw [hlint_eq]
    exact update_deficit_lintegral_le_disc hU hu hbdd hR hball hM_sph

/-- **Isolated removable singularity for bounded-above log-subharmonic functions.** Let `U ⊆ ℂ` be
open, `z₀ ∈ U`, and `φ : ℂ → ℝ` be logarithmically subharmonic on `U \ {z₀}` and bounded above on
some punctured ball `ball z₀ r \ {z₀}` (`0 < r`). Then
`Function.update φ z₀ (Filter.limsup φ (𝓝[≠] z₀))` is logarithmically subharmonic on `U`. -/
theorem IsLogSubharmonicOn.update_limsup_punctured {φ : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hφ : IsLogSubharmonicOn φ (U \ {z₀}))
    (hbdd : ∃ r > 0, ∃ B : ℝ, ∀ z ∈ ball z₀ r \ {z₀}, φ z ≤ B) :
    IsLogSubharmonicOn (Function.update φ z₀ (Filter.limsup φ (𝓝[≠] z₀))) U := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  obtain ⟨r₂, hr₂, B, hB⟩ := hbdd
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hmem_punc : ball z₀ r₀ \ {z₀} ∈ 𝓝[≠] z₀ := ball_sdiff_mem_nhdsNE z₀ hr₀
  have hnonneg_ev : ∀ᶠ z in 𝓝[≠] z₀, 0 ≤ φ z := eventually_of_mem hmem_punc fun z hz ↦
    hφ.nonneg ⟨hball₁ (ball_subset_ball (min_le_left _ _) hz.1), hz.2⟩
  have hleB_ev : ∀ᶠ z in 𝓝[≠] z₀, φ z ≤ B := eventually_of_mem hmem_punc fun z hz ↦
    hB z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  have hbdd_above : (𝓝[≠] z₀).IsBoundedUnder (· ≤ ·) φ := ⟨B, hleB_ev⟩
  have hbdd_below : (𝓝[≠] z₀).IsBoundedUnder (· ≥ ·) φ := ⟨0, hnonneg_ev⟩
  have hL_nonneg : 0 ≤ Filter.limsup φ (𝓝[≠] z₀) :=
    le_limsup_of_frequently_le hnonneg_ev.frequently hbdd_above
  let ψ : ℝ → EReal := fun x ↦ ENNReal.log (ENNReal.ofReal x)
  have hψ_mono : Monotone ψ := fun _ _ h ↦ ENNReal.log_le_log (ENNReal.ofReal_le_ofReal h)
  have hψ_cont : Continuous ψ := ENNReal.continuous_log.comp ENNReal.continuous_ofReal
  have hlim_log : ψ (Filter.limsup φ (𝓝[≠] z₀)) =
      Filter.limsup (fun z ↦ ψ (φ z)) (𝓝[≠] z₀) :=
    hψ_mono.map_limsup_of_continuousAt φ hψ_cont.continuousAt hbdd_above
      hbdd_below.isCoboundedUnder_le
  have hnonneg_all : ∀ z ∈ U, 0 ≤ Function.update φ z₀ (Filter.limsup φ (𝓝[≠] z₀)) z := by
    intro z hz
    by_cases hzz₀ : z = z₀
    · subst hzz₀; simpa using hL_nonneg
    · simpa [Function.update_of_ne hzz₀] using hφ.nonneg ⟨hz, hzz₀⟩
  have hlog_bdd : ∃ r > 0, ∃ B' : ℝ, ∀ z ∈ ball z₀ r \ {z₀},
      ψ (φ z) ≤ (B' : EReal) := by
    let B' : ℝ := Max.max B 1
    refine ⟨r₀, hr₀, Real.log B', fun z hz ↦ ?_⟩
    have hleB : φ z ≤ B' := (hB z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩).trans
      (le_max_left B 1)
    have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    rw [← ENNReal.log_ofReal_of_pos hB'_pos]
    exact hψ_mono hleB
  have hpsh := hφ.isPlurisubharmonicOn_log.update_limsup_punctured hU hz₀ hlog_bdd
  refine ⟨hnonneg_all, hpsh.congr fun z _ ↦ ?_⟩
  by_cases hzz₀ : z = z₀
  · subst hzz₀
    simpa [ψ] using hlim_log.symm
  · simp [Function.update_of_ne hzz₀]

end RemovableSingularity

/-! ### Concrete positive, negative, and boundary-radius sharpness witnesses -/

section Witnesses

/-- **Positive witness vanishing at `0`.** The squared modulus `z ↦ ‖z‖ ^ 2` is logarithmically
subharmonic on `ℂ` (and hence on `ball (0 : ℂ) 1`), even though it vanishes at `0` while being
nonzero elsewhere on `ball (0 : ℂ) 1`. -/
theorem isLogSubharmonicOn_norm_sq :
    IsLogSubharmonicOn (fun z : ℂ ↦ ‖z‖ ^ 2) (ball (0 : ℂ) 1) ∧
      ‖(0 : ℂ)‖ ^ 2 = 0 ∧ (0 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖z‖ ^ 2 ≠ 0 := by
  have hnorm : IsLogSubharmonicOn (fun z : ℂ ↦ ‖z‖) univ :=
    DifferentiableOn.isLogSubharmonicOn_norm isOpen_univ differentiable_id.differentiableOn
  have hsq : IsLogSubharmonicOn (fun z : ℂ ↦ ‖z‖ ^ (2 : ℝ)) (ball (0 : ℂ) 1) :=
    (hnorm.mono (subset_univ _)).rpow (by norm_num)
  have hsq' : IsLogSubharmonicOn (fun z : ℂ ↦ ‖z‖ ^ 2) (ball (0 : ℂ) 1) :=
    hsq.congr fun z _ ↦ by norm_cast
  refine ⟨hsq', by simp, mem_ball_self zero_lt_one,
    fun z _ hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 hz)⟩

/-- **Negative witness on the unit disc.** The smooth radial function `z ↦ 1 - ‖z‖ ^ 2` is not
logarithmically subharmonic on `ball (0 : ℂ) 1`. -/
theorem not_isLogSubharmonicOn_one_sub_norm_sq :
    ¬ IsLogSubharmonicOn (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) (ball (0 : ℂ) 1) := by
  intro hlog
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hD : (fun ζ : ℂ ↦ (0 : ℂ) + ζ • (1 / 2 : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [mem_ball_zero_iff, zero_add, norm_smul, hhalf_norm]
    have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
    linarith
  have hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.log (ENNReal.ofReal (1 - ‖(0 : ℂ) + circleMap 0 1 θ • (1 / 2 : ℂ)‖ ^ 2)) ≤
        (Real.log (3 / 4) : EReal) := by
    intro θ _
    have hnorm : ‖(0 : ℂ) + circleMap 0 1 θ • (1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [zero_add, norm_smul, norm_circleMap_zero, abs_one, one_mul, hhalf_norm]
    rw [hnorm]
    norm_num [ENNReal.log_ofReal_of_pos]
  have hle := hlog.isPlurisubharmonicOn_log.le_of_forall_circle_le
    (mem_ball_self zero_lt_one) hD hM
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    ENNReal.ofReal_one, ENNReal.log_one, EReal.coe_nonneg] at hle
  have hlog_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact hlog_neg.not_ge hle

/-- **Extended logarithmic modulus.** `z ↦ ENNReal.log (ENNReal.ofReal ‖z‖)` (which sends `0` to
`⊥`) is plurisubharmonic on all of `ℂ`. -/
theorem isPlurisubharmonicOn_log_norm_univ :
    IsPlurisubharmonicOn (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z‖)) univ :=
  isPlurisubharmonicOn_log_ofReal_norm isOpen_univ differentiable_id.differentiableOn

/-- **Real totalized logarithm witness.** Because `Real.log 0 = 0`, the real-coerced function
`z ↦ (Real.log ‖z‖ : EReal)` fails to be plurisubharmonic on `ball (0 : ℂ) 1`, even though it is
harmonic (and hence plurisubharmonic) on `ball (0 : ℂ) 1 \ {0}`. -/
theorem not_isPlurisubharmonicOn_coe_real_log_norm :
    ¬ IsPlurisubharmonicOn (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) (ball (0 : ℂ) 1) := by
  intro hpsh
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hD : (fun ζ : ℂ ↦ (0 : ℂ) + ζ • (1 / 2 : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [mem_ball_zero_iff, zero_add, norm_smul, hhalf_norm]
    linarith [mem_closedBall_zero_iff.1 hζ]
  have hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      (Real.log ‖(0 : ℂ) + circleMap 0 1 θ • (1 / 2 : ℂ)‖ : EReal) ≤
        (Real.log (1 / 2) : EReal) := by
    intro θ _
    rw [zero_add, norm_smul, norm_circleMap_zero, abs_one, one_mul, hhalf_norm]
  have hle := hpsh.le_of_forall_circle_le (mem_ball_self zero_lt_one) hD hM
  simp only [norm_zero, Real.log_zero, EReal.coe_zero] at hle
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact hlog_neg.not_ge (EReal.coe_le_coe_iff.1 hle)

/-- On the punctured disc `ball (0 : ℂ) 1 \ {0}`, `z ↦ (Real.log ‖z‖ : EReal)` is harmonic and
therefore plurisubharmonic. -/
theorem isPlurisubharmonicOn_coe_real_log_norm_punctured :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) (ball (0 : ℂ) 1 \ {0}) :=
  HarmonicOnNhd.isPlurisubharmonicOn fun z hz ↦
    analyticAt_id.harmonicAt_log_norm (by simpa using hz.2)

/-- **Circle deficit finiteness for `ρ > 0` even through the pole `0`.** For
`u z := ENNReal.log (ENNReal.ofReal ‖z‖)` and any `ρ > 0`, taking center `w = (ρ : ℂ)` places the
logarithmic pole `0` right on `sphere w ρ` (at angle `θ = π`), yet the boundary deficit integral
over `Ioc 0 (2 * Real.pi)` remains finite. -/
theorem circle_deficit_log_norm_lt_top_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((Real.log (2 * ρ) : EReal) -
        ENNReal.log (ENNReal.ofReal ‖(ρ : ℂ) + circleMap 0 ρ θ‖)).toENNReal) < ⊤ := by
  refine isPlurisubharmonicOn_log_norm_univ.circle_deficit_lt_top isOpen_univ isConnected_univ
    ⟨1, mem_univ _, by simp⟩ hρ (subset_univ _) fun z hz ↦ ?_
  have hnorm : ‖z‖ ≤ 2 * ρ := by
    have htri := norm_le_insert' z (ρ : ℂ)
    have hz_le : ‖z - (ρ : ℂ)‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
    have hρ_norm : ‖(ρ : ℂ)‖ = ρ := Complex.norm_of_nonneg hρ.le
    linarith
  rw [← ENNReal.log_ofReal_of_pos (by positivity : 0 < 2 * ρ)]
  exact ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hnorm)

/-- **Boundary-radius sharpness (`ρ = 0`).** At `ρ = 0` and `w = 0`, the circle
`w + circleMap 0 0 θ` collapses onto the pole `0`, making the boundary deficit integral of
`ENNReal.log (ENNReal.ofReal ‖z‖)` equal to `⊤`. This shows `0 < ρ` cannot be dropped in
`Complex.IsPlurisubharmonicOn.circle_deficit_lt_top`. -/
theorem circle_deficit_log_norm_zero_eq_top :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((0 : EReal) -
        ENNReal.log (ENNReal.ofReal ‖(0 : ℂ) + circleMap 0 0 θ‖)).toENNReal) = ⊤ := by
  have hpoint : ∀ θ : ℝ,
      ((0 : EReal) - ENNReal.log (ENNReal.ofReal ‖(0 : ℂ) + circleMap 0 0 θ‖)).toENNReal = ⊤ :=
    fun θ ↦ by simp [circleMap_zero]
  simp_rw [hpoint, setLIntegral_const, Real.volume_Ioc, sub_zero]
  exact ENNReal.top_mul (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'

end Witnesses

end Complex
