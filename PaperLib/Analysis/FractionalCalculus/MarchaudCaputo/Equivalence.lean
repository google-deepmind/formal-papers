module

public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equivalence of Marchaud–Caputo, Caputo, and Riemann–Liouville Fractional Derivatives

Establishes the bridge theorems connecting the Marchaud–Caputo fractional difference integral
`MeasureTheory.marchaudCaputoDeriv` to the classical Caputo derivative `MeasureTheory.caputoDeriv`
and the Riemann–Liouville fractional derivative of `t ↦ f t - f a` on real Banach spaces `E`:

1. **Caputo equivalence**: `marchaudCaputoDeriv μ a f t = caputoDeriv μ a f t` whenever `f` is
   continuous on `[a, t]`, differentiable on `(a, t)` with `(t - s) ^ (-μ) • deriv f s` integrable
   on `(a, t)`, and Lipschitz near `t` (in particular whenever `ContDiffOn ℝ 1 f (Set.Icc a t)`).
2. **Fubini–FTC Riemann–Liouville bridge**: for `0 < μ < γ ≤ 1` and `HolderOnWith C γ f (Icc a b)`,
   `x ↦ riemannLiouvilleIntegral (1 - μ) a (fun t ↦ f t - f a) x` is differentiable on `(a, b)`
   with derivative `marchaudCaputoDeriv μ a f x`.

## Main declarations

* `MeasureTheory.marchaudCaputoDeriv_eq_caputoDeriv_of_hasDerivAt`: Marchaud–Caputo / Caputo
  equivalence under interior differentiability and upper-endpoint Lipschitz control.
* `MeasureTheory.marchaudCaputoDeriv_eq_caputoDeriv_of_contDiffOn`: Marchaud–Caputo / Caputo
  equivalence for $C^1([a, t])$ functions.
* `MeasureTheory.hasDerivAt_riemannLiouvilleIntegral_sub_eq_marchaudCaputoDeriv`: Fubini–FTC
  Riemann–Liouville bridge on Hölder functions.

## References

* Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari,
  *Parameter estimation in generalized fractional neuronal models*, arXiv:2606.09328 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Real Topology

namespace MeasureTheory

private lemma integrableOn_sub_rpow_Ioo_of_neg_one_lt {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo a t) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ p) volume a t := by
    simpa [sub_self] using (h0.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp h1

private lemma integral_sub_rpow_Ioo_of_neg_one_lt {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    (∫ s in Ioo a t, (t - s) ^ p) = (t - a) ^ (p + 1) / (p + 1) := by
  rcases hat.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) t, sub_self,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

section CaputoEquivalence

/-- **Marchaud–Caputo / Caputo equivalence under pointwise differentiability**: on a real Banach
space `E`, if `μ < 1`, `a < t`, `f` is continuous on `[a, t]`, differentiable on `(a, t)` with
`IntegrableOn (fun s ↦ (t - s) ^ (-μ) • deriv f s) (Ioo a t)`, and `‖f t - f s‖ ≤ L * (t - s)`
near `t`, then `marchaudCaputoDeriv μ a f t = caputoDeriv μ a f t`. -/
theorem marchaudCaputoDeriv_eq_caputoDeriv_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ a t L δ : ℝ} {f : ℝ → E}
    (hμ1 : μ < 1) (hat : a < t) (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Icc a t))
    (hf_diff : ∀ s ∈ Ioo a t, HasDerivAt f (deriv f s) s)
    (hf_int : IntegrableOn (fun s ↦ (t - s) ^ (-μ) • deriv f s) (Ioo a t))
    (hf_lip : ∀ s ∈ Ico (t - δ) t, ‖f t - f s‖ ≤ L * (t - s)) :
    marchaudCaputoDeriv μ a f t = caputoDeriv μ a f t := by
  have hG : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos (sub_pos.mpr hμ1)
  have hL_nn : 0 ≤ L := by
    set s₀ : ℝ := max (a + (t - a) / 2) (t - δ / 2)
    have hs₀_lt : s₀ < t := max_lt (by linarith) (by linarith)
    have hs₀_mem : s₀ ∈ Ico (t - δ) t := ⟨le_trans (by linarith) (le_max_right _ _), hs₀_lt⟩
    have h0 : 0 ≤ L * (t - s₀) := (norm_nonneg _).trans (hf_lip s₀ hs₀_mem)
    exact nonneg_of_mul_nonneg_left h0 (sub_pos.mpr hs₀_lt)
  -- For every ε ∈ (0, min (t - a) δ), integrate by parts on `[a, t - ε]`:
  -- `(t - a)^(-μ) • (f t - f a) + μ • ∫_{(a, t - ε)} (t - s)^(-1 - μ) • (f t - f s) ds`
  -- `= ε^(-μ) • (f t - f (t - ε)) + ∫_{(a, t - ε)} (t - s)^(-μ) • f'(s) ds`.
  have h_ibp : ∀ ε ∈ Ioo (0 : ℝ) (min (t - a) δ),
      (t - a) ^ (-μ) • (f t - f a) +
        μ • ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - μ) • (f t - f s) =
      ε ^ (-μ) • (f t - f (t - ε)) +
        ∫ s in Ioo a (t - ε), (t - s) ^ (-μ) • deriv f s := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε_ta : ε < t - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hatε : a < t - ε := by linarith
    let g : ℝ → E := fun s ↦ -((t - s) ^ (-μ) • (f t - f s))
    let g' : ℝ → E := fun s ↦
      -(μ * (t - s) ^ (-1 - μ)) • (f t - f s) + (t - s) ^ (-μ) • deriv f s
    have hderiv_at : ∀ s ∈ Ioo a (t - ε), HasDerivAt g (g' s) s := fun s hs ↦ by
      have hts : 0 < t - s := by linarith [hs.2, hε0]
      have hd_sub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s :=
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hd_pow : HasDerivAt (fun x : ℝ ↦ (t - x) ^ (-μ))
          ((-μ) * (t - s) ^ (-μ - 1) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (p := -μ) (Or.inl hts.ne')).comp s hd_sub
      have hd_pow' : HasDerivAt (fun x : ℝ ↦ (t - x) ^ (-μ)) (μ * (t - s) ^ (-1 - μ)) s :=
        hd_pow.congr_deriv (by rw [show -μ - 1 = -1 - μ by ring]; ring)
      have hd_f : HasDerivAt (fun x : ℝ ↦ f t - f x) (-deriv f s) s :=
        ((hasDerivAt_const s (f t)).sub
          (hf_diff s ⟨hs.1, lt_trans hs.2 (sub_lt_self t hε0)⟩)).congr_deriv (zero_sub _)
      have hprod := hd_pow'.smul hd_f
      refine hprod.neg.congr_deriv ?_
      dsimp only [g']
      rw [smul_neg, neg_smul, neg_add_rev, neg_neg, add_comm]
    have hcont_g : ContinuousOn g (Icc a (t - ε)) := by
      refine ContinuousOn.neg ?_
      refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl ?_).smul
        (continuousOn_const.sub (hf_cont.mono (Icc_subset_Icc_right (sub_le_self t hε0.le))))
      change t - s ≠ 0
      linarith [hs.2, hε0]
    have h1_int : IntegrableOn (fun s ↦ -(μ * (t - s) ^ (-1 - μ)) • (f t - f s))
        (Ioo a (t - ε)) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      refine ((continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun s hs ↦ Or.inl ?_)).neg).smul
        (continuousOn_const.sub (hf_cont.mono (Icc_subset_Icc_right (sub_le_self t hε0.le))))
      change t - s ≠ 0
      linarith [hs.2, hε0]
    have h2_int : IntegrableOn (fun s ↦ (t - s) ^ (-μ) • deriv f s) (Ioo a (t - ε)) :=
      hf_int.mono_set (Ioo_subset_Ioo_right (sub_le_self t hε0.le))
    have hint_g' : IntervalIntegrable g' volume a (t - ε) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hatε.le).mpr (h1_int.add h2_int)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hatε.le hcont_g
      (fun s hs ↦ hderiv_at s hs) hint_g'
    rw [intervalIntegral.integral_of_le hatε.le, integral_Ioc_eq_integral_Ioo] at hftc
    have hsplit : (∫ s in Ioo a (t - ε), g' s) =
        -(μ • ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - μ) • (f t - f s)) +
          ∫ s in Ioo a (t - ε), (t - s) ^ (-μ) • deriv f s := by
      change (∫ s in Ioo a (t - ε), (-(μ * (t - s) ^ (-1 - μ)) • (f t - f s) +
          (t - s) ^ (-μ) • deriv f s)) = _
      rw [integral_add h1_int h2_int]
      congr 1
      rw [← smul_neg, ← integral_neg, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [neg_smul, smul_neg, mul_smul]
    have hg_diff : g (t - ε) - g a =
        (t - a) ^ (-μ) • (f t - f a) - ε ^ (-μ) • (f t - f (t - ε)) := by
      dsimp only [g]
      rw [show t - (t - ε) = ε by ring, sub_neg_eq_add, neg_add_eq_sub]
    have halg : ∀ (u v i₁ i₂ : E), -i₁ + i₂ = u - v → u + i₁ = v + i₂ := fun u v i₁ i₂ h ↦ by
      rw [eq_sub_iff_add_eq] at h
      calc u + i₁ = (-i₁ + i₂ + v) + i₁ := by rw [← h]
        _ = v + i₂ := by abel
    rw [hsplit, hg_diff] at hftc
    exact halg _ _ _ _ hftc
  -- Take limits as ε → 0⁺
  have hF_lip_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s)) (Ioo a t) := by
    let s₁ : ℝ := max (a + (t - a) / 2) (t - δ / 2)
    have hs₁_gt_a : a < s₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs₁_lt_t : s₁ < t := max_lt (by linarith) (by linarith)
    have hunion : Ioo a t = Ioo a s₁ ∪ Ico s₁ t := (Ioo_union_Ico_eq_Ioo hs₁_gt_a hs₁_lt_t.le).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl ?_).smul
        (continuousOn_const.sub (hf_cont.mono (Icc_subset_Icc_right hs₁_lt_t.le)))
      change t - s ≠ 0
      linarith [hs.2, hs₁_lt_t]
    · have hdom : IntegrableOn (fun s : ℝ ↦ L * (t - s) ^ (-μ)) (Ico s₁ t) := by
        have h0 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-μ)) (Ioo s₁ t) :=
          integrableOn_sub_rpow_Ioo_of_neg_one_lt (p := -μ) (by linarith) hs₁_lt_t.le
        exact ((integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm).mpr h0).const_mul L
      have hmeas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s))
          (volume.restrict (Ico s₁ t)) := by
        have hIoo_m : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s))
            (volume.restrict (Ioo s₁ t)) := by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
          refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).smul
            (continuousOn_const.sub
              (hf_cont.mono (fun s hs ↦ ⟨hs₁_gt_a.le.trans hs.1.le, hs.2.le⟩)))
        exact hIoo_m.mono_measure (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hs_mem : s ∈ Ico (t - δ) t :=
        ⟨le_trans (by linarith [le_max_right (a + (t - a) / 2) (t - δ / 2)]) hs.1, hs.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
      calc (t - s) ^ (-1 - μ) * ‖f t - f s‖
          ≤ (t - s) ^ (-1 - μ) * (L * (t - s)) := by gcongr; exact hf_lip s hs_mem
        _ = L * ((t - s) ^ (-1 - μ) * (t - s) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = L * (t - s) ^ (-μ) := by rw [← Real.rpow_add hts]; congr 2; ring
  -- Limit of indicator integrals as ε → 0⁺
  have htend_I : ∀ {G : ℝ → E}, IntegrableOn G (Ioo a t) →
      Tendsto (fun ε : ℝ ↦ ∫ s in Ioo a (t - ε), G s) (𝓝[>] 0) (𝓝 (∫ s in Ioo a t, G s)) := by
    intro G hG
    have h0 : Tendsto (fun ε : ℝ ↦ ∫ s in Ioo a t, (Ioo a (t - ε)).indicator G s)
        (𝓝[>] 0) (𝓝 (∫ s in Ioo a t, G s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖G s‖) ?_ ?_ hG.norm ?_
      · exact Eventually.of_forall fun ε ↦ hG.aestronglyMeasurable.indicator measurableSet_Ioo
      · exact Eventually.of_forall fun ε ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self _ _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hts] with ε hε
        have hmem : s ∈ Ioo a (t - ε) := ⟨hs.1, by linarith [hε.2]⟩
        exact (indicator_of_mem hmem G).symm
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hat)] with ε hε
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by linarith [hε.1]))]
  have htend_lhs : Tendsto (fun ε : ℝ ↦ (t - a) ^ (-μ) • (f t - f a) +
      μ • ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - μ) • (f t - f s))
      (𝓝[>] 0) (𝓝 (marchaudCaputoRaw μ a f t)) := by
    rw [marchaudCaputoRaw_def, ite_eq_right (not_le.mpr hat)]
    exact tendsto_const_nhds.add ((htend_I hF_lip_int).const_smul μ)
  have htend_err : Tendsto (fun ε : ℝ ↦ ε ^ (-μ) • (f t - f (t - ε))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hup : Tendsto (fun ε : ℝ ↦ L * ε ^ (1 - μ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 - μ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Tendsto (fun ε : ℝ ↦ ε ^ (1 - μ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 - μ))) :=
          ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - μ)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        simpa [Real.zero_rpow (by linarith : 1 - μ ≠ 0)] using hc
      simpa using h0.const_mul L
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hat) hδ)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε_δ : ε < δ := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hmem : t - ε ∈ Ico (t - δ) t := ⟨by linarith, by linarith⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hε0 _)]
    calc ε ^ (-μ) * ‖f t - f (t - ε)‖ ≤ ε ^ (-μ) * (L * (t - (t - ε))) := by
          gcongr; exact hf_lip (t - ε) hmem
      _ = L * (ε ^ (-μ) * ε ^ (1 : ℝ)) := by rw [sub_sub_cancel, Real.rpow_one]; ring
      _ = L * ε ^ (1 - μ) := by rw [← Real.rpow_add hε0]; congr 2; ring
  have htend_rhs : Tendsto (fun ε : ℝ ↦ ε ^ (-μ) • (f t - f (t - ε)) +
      ∫ s in Ioo a (t - ε), (t - s) ^ (-μ) • deriv f s)
      (𝓝[>] 0) (𝓝 (∫ s in Ioo a t, (t - s) ^ (-μ) • deriv f s)) := by
    simpa using htend_err.add (htend_I hf_int)
  have hev_eq : (fun ε : ℝ ↦ (t - a) ^ (-μ) • (f t - f a) +
        μ • ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - μ) • (f t - f s)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ε ^ (-μ) • (f t - f (t - ε)) +
        ∫ s in Ioo a (t - ε), (t - s) ^ (-μ) • deriv f s := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hat) hδ)] with ε hε
    exact h_ibp ε hε
  have hraw_eq : marchaudCaputoRaw μ a f t = ∫ s in Ioo a t, (t - s) ^ (-μ) • deriv f s :=
    tendsto_nhds_unique (htend_lhs.congr' hev_eq) htend_rhs
  rw [marchaudCaputoDeriv_def, hraw_eq, caputoDeriv_def, riemannLiouvilleIntegral_def,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_smul, show (Real.Gamma (1 - μ))⁻¹ * (t - s) ^ (-μ) =
    (t - s) ^ ((1 - μ) - 1) / Real.Gamma (1 - μ) by
    rw [show (1 - μ) - 1 = -μ by ring, div_eq_mul_inv, mul_comm]]

/-- **Marchaud–Caputo / Caputo equivalence on `C^1([a, t])`**: on a real Banach space `E`, if
`μ < 1`, `a < t`, and `f` is `C^1` on `[a, t]`, then `marchaudCaputoDeriv μ a f t =
caputoDeriv μ a f t`. -/
theorem marchaudCaputoDeriv_eq_caputoDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ a t : ℝ} {f : ℝ → E}
    (hμ1 : μ < 1) (hat : a < t) (hf : ContDiffOn ℝ 1 f (Icc a t)) :
    marchaudCaputoDeriv μ a f t = caputoDeriv μ a f t := by
  have hf_cont : ContinuousOn f (Icc a t) := hf.continuousOn
  have hd_cont : ContinuousOn (derivWithin f (Icc a t)) (Icc a t) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hat) le_rfl
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  have hf_diff : ∀ s ∈ Ioo a t, HasDerivAt f (deriv f s) s := fun s hs ↦
    ((hf.differentiableOn (by decide) s (Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  have hderiv_eq : ∀ s ∈ Ioo a t, deriv f s = derivWithin f (Icc a t) s := fun s hs ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
  have hf_int : IntegrableOn (fun s ↦ (t - s) ^ (-μ) • deriv f s) (Ioo a t) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ max L 0 * (t - s) ^ (-μ)) (Ioo a t) :=
      (integrableOn_sub_rpow_Ioo_of_neg_one_lt (p := -μ) (by linarith) hat.le).const_mul _
    have hmeas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-μ) • deriv f s)
        (volume.restrict (Ioo a t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).smul ?_
      exact (hd_cont.mono Ioo_subset_Icc_self).congr fun s hs ↦ hderiv_eq s hs
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _), hderiv_eq s hs]
    calc (t - s) ^ (-μ) * ‖derivWithin f (Icc a t) s‖
        ≤ (t - s) ^ (-μ) * max L 0 := by
          gcongr; exact (hL s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
      _ = max L 0 * (t - s) ^ (-μ) := by ring
  have hf_lip : ∀ s ∈ Ico (t - (t - a)) t, ‖f t - f s‖ ≤ max L 0 * (t - s) := fun s hs ↦ by
    have hs_mem : s ∈ Icc a t := ⟨by linarith [hs.1], hs.2.le⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le (𝕜 := ℝ) (C := max L 0)
      (f := f) (s := Icc a t) (hf.differentiableOn (by decide))
      (fun x hx ↦ (hL x hx).trans (le_max_left L 0))
      (convex_Icc a t) hs_mem ⟨hat.le, le_rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)] at hmvt
    exact hmvt
  exact marchaudCaputoDeriv_eq_caputoDeriv_of_hasDerivAt hμ1 hat (sub_pos.mpr hat)
    hf_cont hf_diff hf_int hf_lip

/-- **Fubini–FTC bridge for Riemann–Liouville derivatives of Hölder functions**: on a real Banach
space `E`, if `0 < μ < γ ≤ 1`, `a < b`, and `HolderOnWith C γ f (Icc a b)`, then on `(a, b)`
`x ↦ riemannLiouvilleIntegral (1 - μ) a (fun t ↦ f t - f a) x` has derivative equal to
`marchaudCaputoDeriv μ a f x`. -/
theorem hasDerivAt_riemannLiouvilleIntegral_sub_eq_marchaudCaputoDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ a b x : ℝ} {C γ : ℝ≥0} {f : ℝ → E}
    (hμ0 : 0 < μ) (hμγ : μ < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1)
    (hx : x ∈ Ioo a b) (hf : HolderOnWith C γ f (Icc a b)) :
    HasDerivAt (riemannLiouvilleIntegral (1 - μ) a (fun t ↦ f t - f a))
      (marchaudCaputoDeriv μ a f x) x := by
  have hab : a < b := hx.1.trans hx.2
  have hγ0 : 0 < (γ : ℝ) := lt_trans hμ0 hμγ
  have hμ1 : μ < 1 := lt_of_lt_of_le hμγ hγ1
  have hG : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos (sub_pos.mpr hμ1)
  have hf_cont : ContinuousOn f (Icc a b) :=
    (hf.uniformContinuousOn (by exact_mod_cast hγ0)).continuousOn
  let h : ℝ → E := fun t ↦ f t - f a
  have hh_cont : ContinuousOn h (Icc a b) := hf_cont.sub continuousOn_const
  let g : ℝ → E := marchaudCaputoDeriv μ a f
  have hg_cont : ContinuousOn g (Ioo a b) :=
    continuousOn_marchaudCaputoDeriv_of_holderOnWith hμ0 hμγ hab hf
  have heq_int : ∀ y ∈ Ioo a b,
      riemannLiouvilleIntegral (1 - μ) a h y = ∫ t in Ioo a y, g t := fun y hy ↦ by
    have hraw_int : ∫ t in Ioo a y, marchaudCaputoRaw μ a f t =
        ∫ s in Ioo a y, (y - s) ^ (-μ) • h s := by
      have hay : a < y := hy.1
      have hyb : y < b := hy.2
      let Ieps : ℝ → ℝ → E := fun ε z ↦ ∫ s in Ioo a z, (z - s + ε) ^ (-μ) • h s
      let Deps : ℝ → ℝ → E := fun ε t ↦
        (t - a + ε) ^ (-μ) • (f t - f a) +
          μ • ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s)
      have hDeps_ftc : ∀ ε > 0, Ieps ε y = ∫ t in Ioo a y, Deps ε t := fun ε hε ↦ by
        have hint_h : IntegrableOn h (Ioo a y) :=
          (hh_cont.mono (Icc_subset_Icc_right hyb.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have h_pow_int1 : ∀ t ∈ Ioo a y,
            (∫ s in Ioo a t, μ * (t - s + ε) ^ (-1 - μ)) = ε ^ (-μ) - (t - a + ε) ^ (-μ) := by
          intro t ht
          have hat : a < t := ht.1
          let p : ℝ → ℝ := fun s ↦ (t - s + ε) ^ (-μ)
          have hp_cont : ContinuousOn p (Icc a t) :=
            ContinuousOn.rpow_const
              ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
              fun s hs ↦ Or.inl (by linarith [hs.2, hε])
          have hp_der : ∀ s ∈ Ioo a t, HasDerivAt p (μ * (t - s + ε) ^ (-1 - μ)) s := fun s hs ↦ by
            have hpos : 0 < t - s + ε := by linarith [hs.2, hε]
            have hlin : HasDerivAt (fun x : ℝ ↦ t - x + ε) (-1) s :=
              (((hasDerivAt_const s t).sub (hasDerivAt_id' s)).add_const ε).congr_deriv (by ring)
            have hpow := (Real.hasDerivAt_rpow_const (p := -μ) (Or.inl hpos.ne')).comp s hlin
            refine hpow.congr_deriv ?_
            rw [show -μ - 1 = -1 - μ by ring]; ring
          have hint_m : IntervalIntegrable (fun s ↦ μ * (t - s + ε) ^ (-1 - μ)) volume a t :=
            ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.rpow_const
              ((continuousOn_const.sub continuousOn_id).add continuousOn_const) fun s hs ↦ by
              rw [uIcc_of_le hat.le] at hs
              exact Or.inl (by linarith [hs.2, hε])))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le hp_cont
            hp_der hint_m
          rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo] at hftc
          simpa [p, sub_self, zero_add] using hftc
        have h_pow_int2 : ∀ s ∈ Ioo a y,
            (∫ t in Ioo s y, (-μ) * (t - s + ε) ^ (-1 - μ)) = (y - s + ε) ^ (-μ) - ε ^ (-μ) := by
          intro s hs
          have hsy : s < y := hs.2
          let p : ℝ → ℝ := fun t ↦ (t - s + ε) ^ (-μ)
          have hp_cont : ContinuousOn p (Icc s y) :=
            ContinuousOn.rpow_const
              ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
              fun t ht ↦ Or.inl (by linarith [ht.1, hε])
          have hp_der : ∀ t ∈ Ioo s y,
              HasDerivAt p ((-μ) * (t - s + ε) ^ (-1 - μ)) t := fun t ht ↦ by
            have hpos : 0 < t - s + ε := by linarith [ht.1, hε]
            have hlin : HasDerivAt (fun x : ℝ ↦ x - s + ε) 1 t :=
              ((hasDerivAt_id' t).sub_const s).add_const ε
            have hpow := (Real.hasDerivAt_rpow_const (p := -μ) (Or.inl hpos.ne')).comp t hlin
            refine hpow.congr_deriv ?_
            rw [show -μ - 1 = -1 - μ by ring]; ring
          have hint_m : IntervalIntegrable (fun t ↦ (-μ) * (t - s + ε) ^ (-1 - μ)) volume s y :=
            ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.rpow_const
              ((continuousOn_id.sub continuousOn_const).add continuousOn_const) fun t ht ↦ by
              rw [uIcc_of_le hsy.le] at ht
              exact Or.inl (by linarith [ht.1, hε])))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsy.le hp_cont
            hp_der hint_m
          rw [intervalIntegral.integral_of_le hsy.le, integral_Ioc_eq_integral_Ioo] at hftc
          simpa [p, sub_self, zero_add] using hftc
        have hDeps_eq : ∀ t ∈ Ioo a y,
            Deps ε t = ε ^ (-μ) • h t - μ • ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s := by
          intro t ht
          have hsub : Ioo a t ⊆ Ioo a y := Ioo_subset_Ioo_right ht.2.le
          have hint_k : IntegrableOn (fun s ↦ (t - s + ε) ^ (-1 - μ) • h t) (Ioo a t) := by
            refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
            exact (ContinuousOn.rpow_const
              ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
              fun s hs ↦ Or.inl (by change t - s + ε ≠ 0; linarith [hs.2, hε])).smul
              (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ h t) (Icc a t))
          have hint_hs : IntegrableOn (fun s ↦ (t - s + ε) ^ (-1 - μ) • h s) (Ioo a t) := by
            have hcont_w : ContinuousOn (fun s ↦ (t - s + ε) ^ (-1 - μ)) (Icc a t) :=
              ContinuousOn.rpow_const
                ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
                fun s hs ↦ Or.inl (by linarith [hs.2, hε])
            obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_w
            refine ((hint_h.mono_set hsub).norm.const_mul (max M_w 0)).mono' ?_ ?_
            · exact ((hcont_w.mono Ioo_subset_Icc_self).aestronglyMeasurable
                measurableSet_Ioo).smul (hint_h.mono_set hsub).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [norm_smul]
              exact mul_le_mul ((hM_w s (Ioo_subset_Icc_self hs)).trans (le_max_left M_w 0))
                le_rfl (norm_nonneg _) (le_max_right M_w 0)
          have hdiff_s : (∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s)) =
              (∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h t) -
                ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s := by
            rw [← integral_sub hint_k hint_hs]
            refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
            dsimp only [h]
            rw [← smul_sub]
            congr 1; abel
          have hk_pull : μ • (∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h t) =
              (ε ^ (-μ) - (t - a + ε) ^ (-μ)) • h t := by
            rw [integral_smul_const, smul_smul, ← integral_const_mul, h_pow_int1 t ht]
          have h1 : Deps ε t = (t - a + ε) ^ (-μ) • h t +
              μ • ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s) := rfl
          rw [h1, hdiff_s, smul_sub μ, hk_pull, sub_smul]
          abel
        let μy : Measure ℝ := volume.restrict (Ioo a y)
        let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
        have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
        have hh_cont_y : ContinuousOn h (Icc a y) := hh_cont.mono (Icc_subset_Icc_right hyb.le)
        obtain ⟨M_h, hM_h⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont_y
        have hM_h_nn : 0 ≤ M_h := (norm_nonneg (h a)).trans (hM_h a ⟨le_rfl, hay.le⟩)
        let K : ℝ × ℝ → E := S.indicator fun p ↦ (p.1 - p.2 + ε) ^ (-1 - μ) • h p.2
        have hK_meas : AEStronglyMeasurable K (μy.prod μy) := by
          refine AEStronglyMeasurable.indicator ?_ hS
          have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2 + ε) ^ (-1 - μ) :=
            ((measurable_fst.sub measurable_snd).add measurable_const).pow_const _
          have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.2) (μy.prod μy) :=
            hint_h.aestronglyMeasurable.comp_snd
          exact hm1.aestronglyMeasurable.smul hm2
        have hK_slice_t : ∀ t ∈ Ioo a y, ∀ s ∈ Ioo a y,
            K (t, s) = (Ioo a t).indicator (fun s ↦ (t - s + ε) ^ (-1 - μ) • h s) s := by
          intro t ht s hs
          dsimp only [K]
          by_cases hst : s < t
          · rw [indicator_of_mem (show (t, s) ∈ S from hst),
              indicator_of_mem (show s ∈ Ioo a t from ⟨hs.1, hst⟩)]
          · rw [indicator_of_notMem (show (t, s) ∉ S from hst),
              indicator_of_notMem (show s ∉ Ioo a t from fun hm ↦ hst hm.2)]
        have hK_slice_s : ∀ s ∈ Ioo a y, ∀ t ∈ Ioo a y,
            K (t, s) = (Ioo s y).indicator (fun t ↦ (t - s + ε) ^ (-1 - μ) • h s) t := by
          intro s hs t ht
          dsimp only [K]
          by_cases hst : s < t
          · rw [indicator_of_mem (show (t, s) ∈ S from hst),
              indicator_of_mem (show t ∈ Ioo s y from ⟨hst, ht.2⟩)]
          · rw [indicator_of_notMem (show (t, s) ∉ S from hst),
              indicator_of_notMem (show t ∉ Ioo s y from fun hm ↦ hst hm.1)]
        have hK_int' : Integrable K (μy.prod μy) := by
          rw [integrable_prod_iff hK_meas]
          have hbd_val : ∀ t ∈ Ioo a y, ∀ s ∈ Ioo a y, ‖K (t, s)‖ ≤ ε ^ (-1 - μ) * M_h := by
            intro t ht s hs
            dsimp only [K]
            by_cases hst : s < t
            · rw [indicator_of_mem (show (t, s) ∈ S from hst), norm_smul,
                Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
              have hts_le : (t - s + ε) ^ (-1 - μ) ≤ ε ^ (-1 - μ) :=
                Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)
              exact mul_le_mul hts_le (hM_h s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
                (Real.rpow_nonneg hε.le _)
            · rw [indicator_of_notMem (show (t, s) ∉ S from hst), norm_zero]
              exact mul_nonneg (Real.rpow_nonneg hε.le _) hM_h_nn
          refine ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Ioo, hK_meas.prodMk_left] with t ht hKt
            refine (integrableOn_const (C := ε ^ (-1 - μ) * M_h)
              (by simp [Real.volume_Ioo])).mono' hKt ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact hbd_val t ht s hs
          · refine (integrableOn_const (C := (y - a) * (ε ^ (-1 - μ) * M_h))
              (by simp [Real.volume_Ioo])).mono' hK_meas.norm.integral_prod_right' ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hK_meas.norm.prodMk_left]
              with t ht hKt_norm
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            have hK_t_norm : IntegrableOn (fun s ↦ ‖K (t, s)‖) (Ioo a y) :=
              (integrableOn_const (C := ε ^ (-1 - μ) * M_h) (by simp [Real.volume_Ioo])).mono'
                hKt_norm (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  simpa using hbd_val t ht s hs)
            calc ∫ s in Ioo a y, ‖K (t, s)‖
                ≤ ∫ _ in Ioo a y, ε ^ (-1 - μ) * M_h :=
                  setIntegral_mono_on hK_t_norm
                    (integrableOn_const (by simp [Real.volume_Ioo]))
                    measurableSet_Ioo fun s hs ↦ hbd_val t ht s hs
              _ = (y - a) * (ε ^ (-1 - μ) * M_h) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
                    ENNReal.toReal_ofReal (by linarith)]
        have hfub := MeasureTheory.integral_integral_swap (f := fun t s ↦ K (t, s)) hK_int'
        have hLHS_sub : ∫ t in Ioo a y, (∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s) =
            ∫ s in Ioo a y, ∫ t in Ioo s y, (t - s + ε) ^ (-1 - μ) • h s := by
          have h1 : (∫ t in Ioo a y, ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s) =
              ∫ t in Ioo a y, ∫ s in Ioo a y, K (t, s) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            have hsub : Ioo a t ⊆ Ioo a y := Ioo_subset_Ioo_right ht.2.le
            have hcon : ∫ s in Ioo a y, K (t, s) =
                ∫ s in Ioo a y, (Ioo a t).indicator (fun s ↦ (t - s + ε) ^ (-1 - μ) • h s) s :=
              setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_t t ht s hs
            rw [hcon, integral_indicator measurableSet_Ioo,
              Measure.restrict_restrict_of_subset hsub]
          have h2 : (∫ s in Ioo a y, ∫ t in Ioo a y, K (t, s)) =
              ∫ s in Ioo a y, ∫ t in Ioo s y, (t - s + ε) ^ (-1 - μ) • h s := by
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hsub : Ioo s y ⊆ Ioo a y := Ioo_subset_Ioo_left hs.1.le
            have hcon : ∫ t in Ioo a y, K (t, s) =
                ∫ t in Ioo a y, (Ioo s y).indicator (fun t ↦ (t - s + ε) ^ (-1 - μ) • h s) t :=
              setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hK_slice_s s hs t ht
            rw [hcon, integral_indicator measurableSet_Ioo,
              Measure.restrict_restrict_of_subset hsub]
          rw [h1, hfub, h2]
        have hLHS_pull : μ • (∫ s in Ioo a y, ∫ t in Ioo s y, (t - s + ε) ^ (-1 - μ) • h s) =
            ∫ s in Ioo a y, (ε ^ (-μ) - (y - s + ε) ^ (-μ)) • h s := by
          rw [← integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          rw [integral_smul_const, smul_smul]
          have hpow' : μ * ∫ t in Ioo s y, (t - s + ε) ^ (-1 - μ) =
              -(∫ t in Ioo s y, (-μ) * (t - s + ε) ^ (-1 - μ)) := by
            rw [integral_const_mul]; ring
          rw [hpow', h_pow_int2 s hs, neg_sub]
        have hint_1 : IntegrableOn (fun t ↦ ε ^ (-μ) • h t) (Ioo a y) :=
          hint_h.smul (ε ^ (-μ))
        have hint_2 : IntegrableOn
            (fun t ↦ μ • ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s) (Ioo a y) := by
          refine Integrable.smul μ ?_
          have hF : Integrable (fun t ↦ ∫ s, K (t, s) ∂μy) μy := hK_int'.integral_prod_left
          refine hF.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hsub : Ioo a t ⊆ Ioo a y := Ioo_subset_Ioo_right ht.2.le
          have hcon : ∫ s in Ioo a y, K (t, s) =
              ∫ s in Ioo a y, (Ioo a t).indicator (fun s ↦ (t - s + ε) ^ (-1 - μ) • h s) s :=
            setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_t t ht s hs
          rw [hcon, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset hsub]
        have hint_3 : IntegrableOn (fun s ↦ (y - s + ε) ^ (-μ) • h s) (Ioo a y) := by
          refine (integrableOn_const (C := ε ^ (-μ) * M_h)
            (by simp [Real.volume_Ioo])).mono' ?_ ?_
          · have hcont_w : ContinuousOn (fun s ↦ (y - s + ε) ^ (-μ)) (Icc a y) :=
              ContinuousOn.rpow_const
                ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
                fun s hs ↦ Or.inl (by linarith [hs.2, hε])
            exact ((hcont_w.mono Ioo_subset_Icc_self).aestronglyMeasurable
              measurableSet_Ioo).smul hint_h.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2, hε]) _)]
            have hle : (y - s + ε) ^ (-μ) ≤ ε ^ (-μ) :=
              Real.rpow_le_rpow_of_nonpos hε (by linarith [hs.2]) (by linarith)
            exact mul_le_mul hle (hM_h s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
              (Real.rpow_nonneg hε.le _)
        have hstep1 : (∫ s in Ioo a y, (y - s + ε) ^ (-μ) • h s) =
            (∫ s in Ioo a y, ε ^ (-μ) • h s) -
              ∫ s in Ioo a y, (ε ^ (-μ) - (y - s + ε) ^ (-μ)) • h s := by
          have hsub_int : IntegrableOn
              (fun s ↦ ε ^ (-μ) • h s - (y - s + ε) ^ (-μ) • h s) (Ioo a y) :=
            hint_1.sub hint_3
          have heq_sub : (∫ s in Ioo a y, (ε ^ (-μ) - (y - s + ε) ^ (-μ)) • h s) =
              ∫ s in Ioo a y, (ε ^ (-μ) • h s - (y - s + ε) ^ (-μ) • h s) :=
            setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ sub_smul _ _ _
          rw [heq_sub, ← integral_sub hint_1 hsub_int]
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (sub_sub_cancel _ _).symm
        have hstep2 : (∫ t in Ioo a y, ε ^ (-μ) • h t) -
              μ • (∫ t in Ioo a y, ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s) =
            ∫ t in Ioo a y, Deps ε t := by
          rw [← integral_smul μ (fun t ↦ ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s),
            ← integral_sub hint_1 hint_2]
          exact (setIntegral_congr_fun measurableSet_Ioo hDeps_eq).symm
        calc Ieps ε y = ∫ s in Ioo a y, (y - s + ε) ^ (-μ) • h s := rfl
          _ = (∫ s in Ioo a y, ε ^ (-μ) • h s) -
                ∫ s in Ioo a y, (ε ^ (-μ) - (y - s + ε) ^ (-μ)) • h s := hstep1
          _ = (∫ t in Ioo a y, ε ^ (-μ) • h t) -
                μ • ∫ t in Ioo a y, ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • h s := by
              rw [← hLHS_pull, ← hLHS_sub]
          _ = ∫ t in Ioo a y, Deps ε t := hstep2
      have htend_Ieps : Tendsto (fun ε : ℝ ↦ Ieps ε y) (𝓝[>] 0)
          (𝓝 (∫ s in Ioo a y, (y - s) ^ (-μ) • h s)) := by
        have hdom : IntegrableOn (fun s : ℝ ↦ (C : ℝ) * (y - a) ^ (γ : ℝ) * (y - s) ^ (-μ))
            (Ioo a y) :=
          (integrableOn_sub_rpow_Ioo_of_neg_one_lt (p := -μ) (a := a) (t := y)
            (by linarith) hay.le).const_mul _
        refine tendsto_integral_filter_of_dominated_convergence
          (fun s ↦ (C : ℝ) * (y - a) ^ (γ : ℝ) * (y - s) ^ (-μ)) ?_ ?_ hdom ?_
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          have hcont_w : ContinuousOn (fun s ↦ (y - s + ε) ^ (-μ)) (Icc a y) :=
            ContinuousOn.rpow_const
              ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
              fun s hs ↦ Or.inl (by linarith [hs.2, hε])
          exact ((hcont_w.mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo).smul
            (((hh_cont.mono (Icc_subset_Icc_right hyb.le)).mono
              Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hys : 0 < y - s := sub_pos.mpr hs.2
          have hd := hf.dist_le ⟨hs.1.le, hs.2.le.trans hyb.le⟩ ⟨le_rfl, hab.le⟩
          rw [dist_eq_norm, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)] at hd
          have hsa_le : (s - a) ^ (γ : ℝ) ≤ (y - a) ^ (γ : ℝ) :=
            Real.rpow_le_rpow (sub_nonneg.mpr hs.1.le) (by linarith [hs.2]) γ.coe_nonneg
          have hw_le : (y - s + ε) ^ (-μ) ≤ (y - s) ^ (-μ) :=
            Real.rpow_le_rpow_of_nonpos hys (by linarith) (by linarith)
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2, hε]) _)]
          calc (y - s + ε) ^ (-μ) * ‖h s‖
              ≤ (y - s) ^ (-μ) * ((C : ℝ) * (y - a) ^ (γ : ℝ)) :=
                mul_le_mul hw_le (hd.trans (mul_le_mul_of_nonneg_left hsa_le C.coe_nonneg))
                  (norm_nonneg _) (Real.rpow_nonneg hys.le _)
            _ = (C : ℝ) * (y - a) ^ (γ : ℝ) * (y - s) ^ (-μ) := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hys : 0 < y - s := sub_pos.mpr hs.2
          have hlim : Tendsto (fun ε : ℝ ↦ (y - s + ε) ^ (-μ)) (𝓝[>] 0)
              (𝓝 ((y - s) ^ (-μ))) := by
            have hadd : Tendsto (fun ε : ℝ ↦ y - s + ε) (𝓝 0) (𝓝 (y - s)) := by
              simpa using (tendsto_const_nhds (x := y - s)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
            exact ((Real.continuousAt_rpow_const (y - s) (-μ) (Or.inl hys.ne')).tendsto.comp
              hadd).mono_left nhdsWithin_le_nhds
          exact hlim.smul_const (h s)
      have htend_Deps : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo a y, Deps ε t) (𝓝[>] 0)
          (𝓝 (∫ t in Ioo a y, marchaudCaputoRaw μ a f t)) := by
        have hdom_D : IntegrableOn
            (fun t : ℝ ↦ (C : ℝ) * (1 + μ / ((γ : ℝ) - μ)) * (t - a) ^ ((γ : ℝ) - μ))
            (Ioo a y) := by
          have hcont_t : ContinuousOn
              (fun t : ℝ ↦ (C : ℝ) * (1 + μ / ((γ : ℝ) - μ)) * (t - a) ^ ((γ : ℝ) - μ))
              (Icc a y) :=
            continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
              fun _ _ ↦ Or.inr (sub_nonneg.mpr hμγ.le))
          exact hcont_t.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        refine tendsto_integral_filter_of_dominated_convergence
          (fun t ↦ (C : ℝ) * (1 + μ / ((γ : ℝ) - μ)) * (t - a) ^ ((γ : ℝ) - μ)) ?_ ?_ hdom_D ?_
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          have hint_h : IntegrableOn h (Ioo a y) :=
            (hh_cont.mono (Icc_subset_Icc_right hyb.le)).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self
          have hcont_1 : ContinuousOn (fun t ↦ (t - a + ε) ^ (-μ) • (f t - f a)) (Icc a y) :=
            (ContinuousOn.rpow_const
              ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
              fun t ht ↦ Or.inl (by change t - a + ε ≠ 0; linarith [ht.1, hε])).smul
              ((hf_cont.mono (Icc_subset_Icc_right hyb.le)).sub continuousOn_const)
          let μy : Measure ℝ := volume.restrict (Ioo a y)
          let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
          have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
          let K₂ : ℝ × ℝ → E := S.indicator fun p ↦ (p.1 - p.2 + ε) ^ (-1 - μ) • (f p.1 - f p.2)
          have hf_meas : AEStronglyMeasurable f μy :=
            ((hf_cont.mono (Icc_subset_Icc_right hyb.le)).mono
              Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
          have hK₂_meas : AEStronglyMeasurable K₂ (μy.prod μy) := by
            refine AEStronglyMeasurable.indicator ?_ hS
            have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2 + ε) ^ (-1 - μ) :=
              ((measurable_fst.sub measurable_snd).add measurable_const).pow_const _
            exact hm1.aestronglyMeasurable.smul (hf_meas.comp_fst.sub hf_meas.comp_snd)
          have hslice_meas : AEStronglyMeasurable (fun t ↦ ∫ s, K₂ (t, s) ∂μy) μy :=
            hK₂_meas.integral_prod_right'
          have hslice_eq : ∀ t ∈ Ioo a y,
              (∫ s, K₂ (t, s) ∂μy) = ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s) := by
            intro t ht
            have hsub : Ioo a t ⊆ Ioo a y := Ioo_subset_Ioo_right ht.2.le
            have hcon : (∫ s in Ioo a y, K₂ (t, s)) = ∫ s in Ioo a y,
                (Ioo a t).indicator (fun s ↦ (t - s + ε) ^ (-1 - μ) • (f t - f s)) s := by
              refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
              dsimp only [K₂]
              by_cases hst : s < t
              · rw [indicator_of_mem (show (t, s) ∈ S from hst),
                  indicator_of_mem (show s ∈ Ioo a t from ⟨hs.1, hst⟩)]
              · rw [indicator_of_notMem (show (t, s) ∉ S from hst),
                  indicator_of_notMem (show s ∉ Ioo a t from fun hm ↦ hst hm.2)]
            rw [hcon, integral_indicator measurableSet_Ioo,
              Measure.restrict_restrict_of_subset hsub]
          have hm_part2 : AEStronglyMeasurable
              (fun t ↦ μ • ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s)) μy :=
            (hslice_meas.const_smul μ).congr (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact congrArg (μ • ·) (hslice_eq t ht))
          exact ((hcont_1.mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo).add hm_part2
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hta : 0 < t - a := sub_pos.mpr ht.1
          have h1_le : ‖(t - a + ε) ^ (-μ) • (f t - f a)‖ ≤ (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) := by
            have hd := hf.dist_le ⟨ht.1.le, ht.2.le.trans hyb.le⟩ ⟨le_rfl, hab.le⟩
            rw [dist_eq_norm, Real.dist_eq, abs_of_pos hta] at hd
            have hw : (t - a + ε) ^ (-μ) ≤ (t - a) ^ (-μ) :=
              Real.rpow_le_rpow_of_nonpos hta (by linarith) (by linarith)
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            calc (t - a + ε) ^ (-μ) * ‖f t - f a‖
                ≤ (t - a) ^ (-μ) * ((C : ℝ) * (t - a) ^ (γ : ℝ)) :=
                  mul_le_mul hw hd (norm_nonneg _) (Real.rpow_nonneg hta.le _)
              _ = (C : ℝ) * ((t - a) ^ (-μ) * (t - a) ^ (γ : ℝ)) := by ring
              _ = (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) := by rw [← Real.rpow_add hta]; congr 2; ring
          have h2_le : ‖μ • ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s)‖ ≤
              (C : ℝ) * (μ / ((γ : ℝ) - μ)) * (t - a) ^ ((γ : ℝ) - μ) := by
            rw [norm_smul, Real.norm_of_nonneg hμ0.le]
            have hdom_s : IntegrableOn
                (fun s : ℝ ↦ (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ)) (Ioo a t) :=
              (integrableOn_sub_rpow_Ioo_of_neg_one_lt (p := (γ : ℝ) - 1 - μ) (a := a) (t := t)
                (by linarith) ht.1.le).const_mul _
            have hint_s : ‖∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s)‖ ≤
                ∫ s in Ioo a t, (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by
              refine norm_integral_le_of_norm_le hdom_s ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              have hts : 0 < t - s := sub_pos.mpr hs.2
              have hd := hf.dist_le ⟨ht.1.le, ht.2.le.trans hyb.le⟩
                ⟨hs.1.le, hs.2.le.trans (ht.2.le.trans hyb.le)⟩
              rw [dist_eq_norm, Real.dist_eq, abs_of_pos hts] at hd
              have hw : (t - s + ε) ^ (-1 - μ) ≤ (t - s) ^ (-1 - μ) :=
                Real.rpow_le_rpow_of_nonpos hts (by linarith) (by linarith)
              rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
              calc (t - s + ε) ^ (-1 - μ) * ‖f t - f s‖
                  ≤ (t - s) ^ (-1 - μ) * ((C : ℝ) * (t - s) ^ (γ : ℝ)) :=
                    mul_le_mul hw hd (norm_nonneg _) (Real.rpow_nonneg hts.le _)
                _ = (C : ℝ) * ((t - s) ^ (-1 - μ) * (t - s) ^ (γ : ℝ)) := by ring
                _ = (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by
                    rw [← Real.rpow_add hts]; congr 2; ring
            rw [integral_const_mul, integral_sub_rpow_Ioo_of_neg_one_lt
              (p := (γ : ℝ) - 1 - μ) (a := a) (t := t) (by linarith) ht.1.le,
              show (γ : ℝ) - 1 - μ + 1 = (γ : ℝ) - μ by ring] at hint_s
            calc μ * ‖∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s)‖
                ≤ μ * ((C : ℝ) * ((t - a) ^ ((γ : ℝ) - μ) / ((γ : ℝ) - μ))) :=
                  mul_le_mul_of_nonneg_left hint_s hμ0.le
              _ = (C : ℝ) * (μ / ((γ : ℝ) - μ)) * (t - a) ^ ((γ : ℝ) - μ) := by ring
          calc ‖Deps ε t‖
              ≤ ‖(t - a + ε) ^ (-μ) • (f t - f a)‖ +
                  ‖μ • ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s)‖ := norm_add_le _ _
            _ ≤ (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) +
                  (C : ℝ) * (μ / ((γ : ℝ) - μ)) * (t - a) ^ ((γ : ℝ) - μ) := add_le_add h1_le h2_le
            _ = (C : ℝ) * (1 + μ / ((γ : ℝ) - μ)) * (t - a) ^ ((γ : ℝ) - μ) := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hta : 0 < t - a := sub_pos.mpr ht.1
          rw [marchaudCaputoRaw_def, ite_eq_right (not_le.mpr ht.1)]
          have htend1 : Tendsto (fun ε : ℝ ↦ (t - a + ε) ^ (-μ) • (f t - f a)) (𝓝[>] 0)
              (𝓝 ((t - a) ^ (-μ) • (f t - f a))) := by
            have hadd : Tendsto (fun ε : ℝ ↦ t - a + ε) (𝓝 0) (𝓝 (t - a)) := by
              simpa using (tendsto_const_nhds (x := t - a)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
            exact (((Real.continuousAt_rpow_const (t - a) (-μ) (Or.inl hta.ne')).tendsto.comp
              hadd).mono_left nhdsWithin_le_nhds).smul_const _
          have htend2 : Tendsto (fun ε : ℝ ↦ ∫ s in Ioo a t, (t - s + ε) ^ (-1 - μ) • (f t - f s))
              (𝓝[>] 0) (𝓝 (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s))) := by
            have hdom_s : IntegrableOn
                (fun s : ℝ ↦ (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ)) (Ioo a t) :=
              (integrableOn_sub_rpow_Ioo_of_neg_one_lt (p := (γ : ℝ) - 1 - μ) (a := a) (t := t)
                (by linarith) ht.1.le).const_mul _
            refine tendsto_integral_filter_of_dominated_convergence
              (fun s ↦ (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ)) ?_ ?_ hdom_s ?_
            · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
              have hcont_w : ContinuousOn (fun s ↦ (t - s + ε) ^ (-1 - μ)) (Icc a t) :=
                ContinuousOn.rpow_const
                  ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
                  fun s hs ↦ Or.inl (by linarith [hs.2, hε])
              exact ((hcont_w.mono Ioo_subset_Icc_self).aestronglyMeasurable
                measurableSet_Ioo).smul
                ((continuousOn_const.sub
                  ((hf_cont.mono (Icc_subset_Icc_right (ht.2.le.trans hyb.le))).mono
                    Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
            · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              have hts : 0 < t - s := sub_pos.mpr hs.2
              have hd := hf.dist_le ⟨ht.1.le, ht.2.le.trans hyb.le⟩
                ⟨hs.1.le, hs.2.le.trans (ht.2.le.trans hyb.le)⟩
              rw [dist_eq_norm, Real.dist_eq, abs_of_pos hts] at hd
              have hw : (t - s + ε) ^ (-1 - μ) ≤ (t - s) ^ (-1 - μ) :=
                Real.rpow_le_rpow_of_nonpos hts (by linarith) (by linarith)
              rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
              calc (t - s + ε) ^ (-1 - μ) * ‖f t - f s‖
                  ≤ (t - s) ^ (-1 - μ) * ((C : ℝ) * (t - s) ^ (γ : ℝ)) :=
                    mul_le_mul hw hd (norm_nonneg _) (Real.rpow_nonneg hts.le _)
                _ = (C : ℝ) * ((t - s) ^ (-1 - μ) * (t - s) ^ (γ : ℝ)) := by ring
                _ = (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by
                    rw [← Real.rpow_add hts]; congr 2; ring
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              have hts : 0 < t - s := sub_pos.mpr hs.2
              have hadd : Tendsto (fun ε : ℝ ↦ t - s + ε) (𝓝 0) (𝓝 (t - s)) := by
                simpa using (tendsto_const_nhds (x := t - s)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
              exact (((Real.continuousAt_rpow_const (t - s) (-1 - μ) (Or.inl hts.ne')).tendsto.comp
                hadd).mono_left nhdsWithin_le_nhds).smul_const _
          exact htend1.add (htend2.const_smul μ)
      have hev_eq : (fun ε : ℝ ↦ Ieps ε y) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ∫ t in Ioo a y, Deps ε t := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact hDeps_ftc ε hε
      exact (tendsto_nhds_unique (htend_Ieps.congr' hev_eq) htend_Deps).symm
    rw [riemannLiouvilleIntegral_def, show (1 - μ) - 1 = -μ by ring]
    have hp1 : (∫ s in Ioo a y, ((y - s) ^ (-μ) / Real.Gamma (1 - μ)) • h s) =
        (Real.Gamma (1 - μ))⁻¹ • ∫ s in Ioo a y, (y - s) ^ (-μ) • h s := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul]
    rw [hp1, ← hraw_int, ← integral_smul]
    rfl
  set x₀ : ℝ := (a + x) / 2
  set x₁ : ℝ := (x + b) / 2
  have hx₀_mem : x₀ ∈ Ioo a x := by dsimp only [x₀]; exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
  have hx₁_mem : x₁ ∈ Ioo x b := by dsimp only [x₁]; exact ⟨by linarith [hx.2], by linarith [hx.2]⟩
  have hg_cont_sub : ContinuousOn g (Icc x₀ x₁) :=
    hg_cont.mono fun t ht ↦ ⟨lt_of_lt_of_le hx₀_mem.1 ht.1, lt_of_le_of_lt ht.2 hx₁_mem.2⟩
  let clamp : ℝ → ℝ := fun t ↦ max x₀ (min x₁ t)
  have hclamp_mem : ∀ t, clamp t ∈ Icc x₀ x₁ := fun t ↦
    ⟨le_max_left _ _, max_le (by linarith [hx₀_mem.2, hx₁_mem.1]) (min_le_left _ _)⟩
  let gext : ℝ → E := fun t ↦ g (clamp t)
  have hgext_cont : Continuous gext :=
    hg_cont_sub.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hclamp_mem
  have hgext_eq : EqOn gext g (Icc x₀ x₁) := fun t ht ↦ by
    simp [gext, clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hg_int_y : ∀ y ∈ Ioo x₀ x₁,
      riemannLiouvilleIntegral (1 - μ) a h y =
        (∫ t in Ioo a x₀, g t) + ∫ t in x₀..y, gext t := fun y hy ↦ by
    have hy_ab : y ∈ Ioo a b := ⟨hx₀_mem.1.trans hy.1, hy.2.trans hx₁_mem.2⟩
    rw [heq_int y hy_ab]
    have hunion : Ioo a y = Ioo a x₀ ∪ Ico x₀ y := (Ioo_union_Ico_eq_Ioo hx₀_mem.1 hy.1.le).symm
    have hdisj : Disjoint (Ioo a x₀) (Ico x₀ y) :=
      disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hg_int_ab : IntegrableOn g (Ioo a y) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ |Real.Gamma (1 - μ)|⁻¹ *
          ((C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (1 + μ / ((γ : ℝ) - μ)))) (Ioo a y) := by
        have hc : ContinuousOn (fun t : ℝ ↦ |Real.Gamma (1 - μ)|⁻¹ *
            ((C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (1 + μ / ((γ : ℝ) - μ)))) (Icc a y) :=
          continuousOn_const.mul ((continuousOn_const.mul
            (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
              fun _ _ ↦ Or.inr (sub_nonneg.mpr hμγ.le))).mul continuousOn_const)
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo a y)) :=
        (hg_cont.mono (Ioo_subset_Ioo_right hy_ab.2.le)).aestronglyMeasurable measurableSet_Ioo
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact norm_marchaudCaputoDeriv_le_of_holderOnWith hμ0.le hμγ ht.1.le
        (hf.mono (Icc_subset_Icc_right (ht.2.le.trans hy_ab.2.le)))
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hg_int_ab.mono_set (Ioo_subset_Ioo_right hy.1.le))
        (hg_int_ab.mono_set (Ico_subset_Ioo_left hx₀_mem.1)),
      integral_Ico_eq_integral_Ioo]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1.le]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hy.1.le] at ht
      exact (hgext_eq ⟨ht.1, ht.2.trans hy.2.le⟩).symm
  have hderiv_ext : HasDerivAt (fun y ↦ (∫ t in Ioo a x₀, g t) + ∫ t in x₀..y, gext t)
      (gext x) x := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hgext_cont.intervalIntegrable x₀ x)
      hgext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hgext_cont.continuousAt
    exact ((hasDerivAt_const x (∫ t in Ioo a x₀, g t)).add hd).congr_deriv (by simp)
  rw [hgext_eq ⟨hx₀_mem.2.le, hx₁_mem.1.le⟩] at hderiv_ext
  exact hderiv_ext.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hx₀_mem.2 hx₁_mem.1] with y hy
    exact hg_int_y y hy)

end CaputoEquivalence

end MeasureTheory
