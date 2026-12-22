module

public import PaperLib.Analysis.Semigroups.BiContinuousGeneration

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Hille--Yosida and Lumer--Phillips Theory for Bi-Continuous Semigroups

Generator uniqueness, Laplace resolvent representation, generator dissipativity for contraction
bi-continuous semigroups, generator compatibility on `S.Mixed`, and the Yosida approximation
proof of the bi-continuous Lumer--Phillips theorems on sequentially `S.Mixed`-complete Saks
spaces, under standard Lean axioms.

## Main declarations

* `LocallyConvex.SaksSpace.seqIntervalIntegral_eq_sub_of_hasDeriv_right`
* `LocallyConvex.BiContinuousSemigroup.eq_of_generator_eq`
* `LocallyConvex.BiContinuousSemigroup.laplaceResolvent`, `laplaceResolvent_tendsto`,
  `laplaceResolvent_apply`, `norm_laplaceResolvent_le`,
  `isResolventAt_generator_laplaceResolvent`, `mem_resolventSet_generator`,
  `generator_resolvent_eq_laplaceResolvent`, `norm_generator_resolvent_le`
* `LocallyConvex.BiContinuousSemigroup.isNormDissipative_generator_of_isContraction`,
  `LocallyConvex.BiContinuousSemigroup.isSeminormDissipative_generator_of_contractive`
* `LocallyConvex.LCSemigroup.generator_toBiContinuousSemigroup`
* `LocallyConvex.BiContinuousSemigroup.yosida_contraction_of_biDense_dissipative`,
  `LocallyConvex.BiContinuousSemigroup.biContinuous_contraction_iff_surjective`,
  `LocallyConvex.BiContinuousSemigroup.biContinuous_contraction_seminorms_iff`

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped NNReal

universe u v

namespace LocallyConvex

/-! ### 1. Fundamental Theorem of Calculus and Semigroup Uniqueness -/

section FTCAndUniqueness

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Fundamental theorem of calculus** for `S.seqIntervalIntegral` using `S.coarseTopology`
right derivatives on `(a, b)`. -/
theorem SaksSpace.seqIntervalIntegral_eq_sub_of_hasDeriv_right (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {F f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (F s)) (Icc a b))
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, Tendsto (fun h : ℝ ↦ algebraMap ℝ 𝕜 h⁻¹ • (F (s + h) - F s))
      (𝓝[>] 0) (@nhds X S.coarseTopology (f s))) :
    S.seqIntervalIntegral f a b = F b - F a := by
  refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
  rw [S.strongDual_coarse_seqIntervalIntegral hab hf_cont hf_bdd φ, map_sub, map_sub]
  let g : ℝ → 𝕜 := fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (F s))
  let g' : ℝ → 𝕜 := fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (f s))
  have hderiv_r : ∀ s ∈ Ioo a b, HasDerivWithinAt g (g' s) (Ioi s) s := fun s hs ↦ by
    have hderiv' : Tendsto (fun h : ℝ ↦ toWithLinTop 𝕜 S.coarseTopology
        (algebraMap ℝ 𝕜 h⁻¹ • (F (s + h) - F s))) (𝓝[>] 0)
        (𝓝 (toWithLinTop 𝕜 S.coarseTopology (f s))) := hderiv s hs
    have hlim_φ : Tendsto (fun h : ℝ ↦ (h : 𝕜)⁻¹ * (g (s + h) - g s)) (𝓝[>] 0) (𝓝 (g' s)) :=
      ((φ.continuous.tendsto _).comp hderiv').congr' (eventually_nhdsWithin_of_forall fun h _ ↦ by
        dsimp only [Function.comp_apply, g]; rw [map_smul, map_smul, map_sub, map_sub,
          smul_eq_mul, map_inv₀ (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal])
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl s)]
    refine (hlim_φ.comp (tendsto_nhdsWithin_iff.mpr ⟨((continuous_sub_right s).tendsto s
      |>.mono_left nhdsWithin_le_nhds).trans_eq (by simp), eventually_nhdsWithin_of_forall
      fun _ hy ↦ sub_pos.mpr hy⟩)).congr' (eventually_nhdsWithin_of_forall fun y _ ↦ by
        dsimp only [Function.comp_apply, slope]; rw [vsub_eq_sub, add_sub_cancel,
          ← algebraMap_smul 𝕜, smul_eq_mul, map_inv₀ (algebraMap ℝ 𝕜),
          RCLike.algebraMap_eq_ofReal])
  simpa [g, g'] using intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (φ.continuous.comp_continuousOn hF_cont) hderiv_r
    ((φ.continuous.comp_continuousOn hf_cont).mono (uIcc_of_le hab).subset).intervalIntegrable

namespace BiContinuousSemigroup

variable {S : SaksSpace 𝕜 X}

omit [CompleteSpace X] in
private lemma toNNReal_sub_add {t s h : ℝ} (hsh : s + h ≤ t) (hh : 0 ≤ h) :
    (t - s).toNNReal = (t - (s + h)).toNNReal + h.toNNReal := by
  ext; simp [Real.coe_toNNReal _ (by linarith : 0 ≤ t - s),
    Real.coe_toNNReal _ (by linarith : 0 ≤ t - (s + h)), Real.coe_toNNReal _ hh]; ring

omit [CompleteSpace X] in
private lemma toNNReal_add_comm_left {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (s + h).toNNReal = h.toNNReal + s.toNNReal := by
  ext; simp [Real.coe_toNNReal _ hh, Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (add_nonneg hs hh), add_comm]

private lemma tendsto_uniform_mixed_zero (U : BiContinuousSemigroup S) (t : ℝ≥0) {u : ℕ → X}
    {u₀ : X} (hu : Tendsto u atTop (@nhds X S.mixedTopology u₀))
    {r : ℕ → ℝ≥0} (hr : ∀ᶠ n in atTop, r n ∈ Icc (0 : ℝ≥0) t) :
    Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (U (r n) (u n - u₀))) atTop (𝓝 0) := by
  have htu := U.tendstoUniformlyOn_mixed_of_tendsto_mixed t hu
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Mixed,
    tendsto_comap_iff] at htu
  intro W hW; obtain ⟨S₁, hS₁, _, hS₂, hsub⟩ := mem_prod_iff.mp (htu hW)
  change ∀ᶠ n in atTop, toWithLinTop 𝕜 S.mixedTopology (U (r n) (u n - u₀)) ∈ W
  filter_upwards [hS₁, hr] with n hn₁ hn₂; simpa [sub_zero] using hsub (mk_mem_prod hn₁ (hS₂ hn₂))

private lemma duhamel_orbit_continuousOn (U V : BiContinuousSemigroup S) (x : X) (t : ℝ≥0) :
    ContinuousOn (fun s : ℝ ↦ toWithLinTop 𝕜 S.coarseTopology
      (U ((t : ℝ) - s).toNNReal (V s.toNNReal x))) (Icc 0 (t : ℝ)) := by
  let _ : IsTopologicalAddGroup S.Mixed := S.isHausdorffLCS_mixed.toIsTopologicalAddGroup
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun {s} {s₀} hs ↦ ?_
  have hs_val := (continuous_subtypeVal.tendsto s₀).comp hs; let u₀ : X := V (s₀ : ℝ).toNNReal x
  have hu_mix : Tendsto (fun n ↦ V (s n : ℝ).toNNReal x) atTop (@nhds X S.mixedTopology u₀) :=
    S.tendsto_mixedTopology_iff.mpr ⟨(V.isBounded_orbit_image x t.val_nonneg (a := 0)).subset <| by
      rintro _ ⟨n, rfl⟩; exact mem_image_of_mem _ (s n).property,
      (((V.continuous_coarse_orbit x).comp continuous_real_toNNReal).tendsto (s₀ : ℝ)).comp
        hs_val⟩
  have hp1 := U.tendsto_uniform_mixed_zero t hu_mix (Eventually.of_forall fun n ↦
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (s n).property.2)]
      exact sub_le_self _ (s n).property.1)⟩)
  have hp2 : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology
      (U ((t : ℝ) - (s n : ℝ)).toNNReal u₀)) atTop
      (𝓝 (toWithLinTop 𝕜 S.mixedTopology (U ((t : ℝ) - (s₀ : ℝ)).toNNReal u₀))) :=
    S.tendsto_mixedTopology_iff.mpr ⟨(U.isBounded_orbit_image u₀ t.val_nonneg
        (a := 0)).subset <| by
      rintro _ ⟨n, rfl⟩
      exact ⟨_, ⟨sub_nonneg.mpr (s n).property.2, sub_le_self _ (s n).property.1⟩, rfl⟩,
      (((U.continuous_coarse_orbit u₀).comp (continuous_real_toNNReal.comp
        (continuous_const.sub continuous_id))).tendsto (s₀ : ℝ)).comp hs_val⟩
  have hsum := hp1.add hp2; rw [zero_add] at hsum; exact (hsum.congr fun n ↦ by
    rw [← (toWithLinTop 𝕜 S.mixedTopology).map_add, ← (U _).map_add, sub_add_cancel]; rfl
    ).mono_right (nhds_mono S.mixed_le_coarse)

/-- **Uniqueness of bi-continuous semigroups**: two bi-continuous semigroups on a sequentially
`S.Mixed`-complete Saks space with equal generators coincide (without C-sequentiality). -/
theorem eq_of_generator_eq [IsSeqComplete S.Mixed] {U V : BiContinuousSemigroup S}
    (hgen : U.generator = V.generator) : U = V := by
  let _ : IsTopologicalAddGroup S.Mixed := S.isHausdorffLCS_mixed.toIsTopologicalAddGroup
  let _ : T2Space S.Mixed := S.isHausdorffLCS_mixed.toT2Space; ext t z
  have hon_dom : ∀ x : V.generator.domain, U t (x : X) = V t (x : X) := fun x ↦ by
    let F : ℝ → X := fun s ↦ U ((t : ℝ) - s).toNNReal (V s.toNNReal (x : X))
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), Tendsto (fun h : ℝ ↦
        algebraMap ℝ 𝕜 h⁻¹ • (F (s + h) - F s)) (𝓝[>] 0) (@nhds X S.coarseTopology 0) :=
      fun s hs ↦ tendsto_of_seq_tendsto fun h hh ↦ by
        let y : X := V s.toNNReal (x : X); let e := toWithLinTop 𝕜 S.mixedTopology
        obtain ⟨hVs_dom, _⟩ := V.map_mem_generator_domain s.toNNReal x
        have hUs_dom : y ∈ U.generator.domain := hgen ▸ hVs_dom
        have hUs_eq : U.generator ⟨y, hUs_dom⟩ = V.generator ⟨_, hVs_dom⟩ :=
          (by rintro _ rfl _; rfl : ∀ G : X →ₗ.[𝕜] X, G = V.generator →
            ∀ h : y ∈ G.domain, G ⟨y, h⟩ = V.generator ⟨_, hVs_dom⟩) U.generator hgen hUs_dom
        let w : ℕ → X := fun n ↦ algebraMap ℝ 𝕜 (h n)⁻¹ • (V (h n).toNNReal y - y) -
          algebraMap ℝ 𝕜 (h n)⁻¹ • (U (h n).toNNReal y - y)
        have hw_zero : Tendsto w atTop (@nhds X S.mixedTopology 0) := by
          have hV : Tendsto (fun r : ℝ ↦ e (algebraMap ℝ 𝕜 r⁻¹ • (V r.toNNReal y - y)))
              (𝓝[>] 0) (𝓝 (e (V.generator ⟨y, hVs_dom⟩))) := V.tendsto_generator_mixed _
          have hU : Tendsto (fun r : ℝ ↦ e (algebraMap ℝ 𝕜 r⁻¹ • (U r.toNNReal y - y)))
              (𝓝[>] 0) (𝓝 (e (U.generator ⟨y, hUs_dom⟩))) := U.tendsto_generator_mixed _
          have hsub := (hV.comp hh).sub (hU.comp hh); rw [hUs_eq, sub_self] at hsub
          exact hsub.congr fun n ↦ by change e _ - e _ = e (w n); rw [← map_sub]
        have h_ev : ∀ᶠ n in atTop, 0 < h n ∧ h n < (t : ℝ) - s :=
          hh (Ioo_mem_nhdsGT (sub_pos.mpr hs.2))
        have hU_zero := U.tendsto_uniform_mixed_zero t hw_zero (r := fun n ↦
          ((t : ℝ) - (s + h n)).toNNReal) (h_ev.mono fun n hhn ↦ ⟨NNReal.coe_nonneg _,
            NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ (by linarith [hhn.2])]
                                     exact sub_le_self _ (by linarith [hs.1, hhn.1]))⟩)
        refine (hU_zero.mono_right (nhds_mono S.mixed_le_coarse)).congr' ?_
        filter_upwards [h_ev] with n ⟨hh0, _⟩; dsimp only [Function.comp_apply]; rw [sub_zero]
        change toWithLinTop 𝕜 S.coarseTopology (U ((t : ℝ) - (s + h n)).toNNReal (w n)) =
          toWithLinTop 𝕜 S.coarseTopology (algebraMap ℝ 𝕜 (h n)⁻¹ • (F (s + h n) - F s))
        congr 1; dsimp only [F, y, w]
        rw [toNNReal_add_comm_left (s := s) hs.1.le hh0.le, V.map_add_apply,
          toNNReal_sub_add (s := s) (by linarith) hh0.le, U.map_add_apply,
          ← (U _).map_sub, ← (U _).map_smul, ← smul_sub]; congr 1; congr 1; abel
    have hftc := S.seqIntervalIntegral_eq_sub_of_hasDeriv_right t.val_nonneg
      (duhamel_orbit_continuousOn U V (x : X) t) continuousOn_const
      (isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hderiv
    rw [S.seqIntervalIntegral_const (0 : X) t.val_nonneg, smul_zero] at hftc
    change 0 = F (t : ℝ) - F 0 at hftc
    rw [show F 0 = U t (x : X) by simp [F, Real.toNNReal_zero, Real.toNNReal_coe],
      show F (t : ℝ) = V t (x : X) by simp [F, Real.toNNReal_zero, Real.toNNReal_coe]] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  obtain ⟨u, hbdd, hu_coarse⟩ :=
    (SaksSpace.isBiDenseDomain_iff S V.generator).mp V.isBiDenseDomain_generator z
  have hu_mix := S.tendsto_mixedTopology_iff.mpr ⟨hbdd, hu_coarse⟩
  exact congrArg (toWithLinTop 𝕜 S.mixedTopology).symm (tendsto_nhds_unique
    ((U.op_seqContinuous_mixed t _ _ hu_mix).congr fun n ↦ hon_dom (u n))
    (V.op_seqContinuous_mixed t _ _ hu_mix))

end BiContinuousSemigroup
end FTCAndUniqueness

/-! ### 2. Laplace Resolvent Formula and Dissipativity of Contraction Generators -/

section LaplaceResolvent

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private lemma tendsto_inv_smul_seqIntervalIntegral_coarse (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {g : ℝ → X}
    (hg_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (g s)) (Ici 0))
    (hg_bdd : ∀ T₀ : ℝ, 0 ≤ T₀ → Bornology.IsBounded (g '' Icc 0 T₀)) :
    Tendsto (fun h : ℝ ↦ algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral g 0 h)
      (𝓝[>] 0) (@nhds X S.coarseTopology (g 0)) := by
  let e := toWithLinTop 𝕜 S.coarseTopology
  let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
  refine ((PolynormableSpace.withSeminorms 𝕜 S.Coarse).tendsto_nhds _ (e (g 0))).mpr
    fun p ε hε ↦ ?_; let p₀ : Seminorm 𝕜 X := p.val.comp e.toLinearMap
  have hcont_p : Tendsto (fun s : ℝ ↦ p₀ (g s - g 0)) (𝓝[≥] 0) (𝓝 0) := by
    have h1 := (p.property.tendsto 0).comp (by simpa [e, sub_self] using
      (hg_cont 0 (mem_Ici.mpr le_rfl)).tendsto.sub_const (e (g 0)) :
      Tendsto (fun s : ℝ ↦ e (g s) - e (g 0)) (𝓝[≥] 0) (𝓝 0))
    rw [_root_.map_zero] at h1; exact h1.congr' (Eventually.of_forall fun s ↦ by
      change p.val (e (g s) - e (g 0)) = p₀ (g s - g 0); rw [← map_sub]; rfl)
  obtain ⟨U, hU_open, h0U, hU_within⟩ := mem_nhdsWithin.mp ((tendsto_order.mp hcont_p).2 ε hε)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh; have hh_pos : 0 < h := hh.1
  have hsub_cont : ContinuousOn (fun s ↦ e (g s - g 0)) (Icc 0 h) :=
    ((hg_cont.mono Icc_subset_Ici_self).sub continuousOn_const).congr fun s _ ↦
      (e.map_sub (g s) (g 0)).symm
  have hsub_bdd : Bornology.IsBounded ((fun s ↦ g s - g 0) '' Icc 0 h) := by
    obtain ⟨M, hM⟩ := (hg_bdd h hh_pos.le).exists_norm_le
    exact isBounded_iff_forall_norm_le.mpr ⟨M + ‖g 0‖, fun _ ⟨s, hs, hs'⟩ ↦
      hs' ▸ (norm_sub_le _ _).trans (add_le_add (hM _ (mem_image_of_mem _ hs)) le_rfl)⟩
  have heq : algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral g 0 h - g 0 =
      algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral (fun s ↦ g s - g 0) 0 h := by
    have hdiff := S.seqIntervalIntegral_sub hh_pos.le (hg_cont.mono Icc_subset_Ici_self)
      (hg_bdd h hh_pos.le) continuousOn_const
      (isBounded_iff_forall_norm_le.mpr ⟨‖g 0‖, by rintro _ ⟨_, _, rfl⟩; rfl⟩)
    rw [S.seqIntervalIntegral_const (g 0) hh_pos.le, sub_zero] at hdiff
    rw [hdiff, smul_sub, smul_smul, ← RingHom.map_mul, inv_mul_cancel₀ hh_pos.ne',
      RingHom.map_one, one_smul]
  change p.val (e (algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral g 0 h) - e (g 0)) < ε
  rw [← map_sub, heq]; change p₀ (algebraMap ℝ 𝕜 h⁻¹ • _) < ε
  rw [map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
  have hp₀c : Continuous (p₀.comp e.symm.toLinearMap) := p.property
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hh_pos.le⟩
    (hp₀c.comp_continuousOn hsub_cont)
  have hint_le : ∫ s in (0 : ℝ)..h, p₀ (g s - g 0) ≤ h * p₀ (g s₀ - g 0) :=
    (intervalIntegral.integral_mono_on hh_pos.le (hp₀c.comp_continuousOn
      (hsub_cont.mono (uIcc_of_le hh_pos.le).subset)).intervalIntegrable
      intervalIntegrable_const fun s hs ↦ hs₀_max hs).trans_eq (by simp)
  exact ((mul_le_mul_of_nonneg_left ((S.seminorm_seqIntervalIntegral_le hh_pos.le p₀ p.property
    hsub_cont hsub_bdd).trans hint_le) (inv_nonneg.mpr hh_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hh_pos.ne' _)).trans_lt (hU_within ⟨hδ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs₀.1]
      exact hs₀.2.trans_lt hh.2), hs₀.1⟩)

omit [NormedSpace 𝕜 X] [CompleteSpace X] in
private lemma abs_exp_mul_sub_one_div_le (lam : ℝ) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    |(Real.exp (lam * h) - 1) / h| ≤ |lam| * Real.exp |lam| := by
  have hftc : ∫ s in (0 : ℝ)..h, lam * Real.exp (lam * s) = Real.exp (lam * h) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ((Real.hasDerivAt_exp
      (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s ↦ lam * Real.exp (lam * s)).intervalIntegrable 0 h)]
    simp [mul_zero, Real.exp_zero]
  have hbd : ‖Real.exp (lam * h) - 1‖ ≤ (|lam| * Real.exp |lam|) * |h - 0| := by
    rw [← hftc]; refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le hh.1.le] at hs; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_pos hs.1]
      exact mul_le_of_le_one_right (abs_nonneg lam) (hs.2.trans hh.2)))) (abs_nonneg lam)
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos hh.1] at hbd
  rwa [abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]

omit [NormedSpace 𝕜 X] [CompleteSpace X] in
private lemma integral_exp_mul_le {a : ℝ} (ha : a < 0) {N : ℝ} :
    ∫ s in (0 : ℝ)..N, Real.exp (a * s) ≤ (-a)⁻¹ := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) N,
      HasDerivAt (fun u : ℝ ↦ a⁻¹ * Real.exp (a * u)) (Real.exp (a * s)) s := fun s _ ↦
    (((Real.hasDerivAt_exp (a * s)).comp s ((hasDerivAt_id s).const_mul a)).const_mul
      a⁻¹).congr_deriv (by change a⁻¹ * (Real.exp (a * s) * (a * 1)) = _; field_simp [ha.ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 N),
    mul_zero, Real.exp_zero, mul_one, show a⁻¹ * Real.exp (a * N) - a⁻¹ =
      (-a)⁻¹ * (1 - Real.exp (a * N)) by rw [inv_neg]; ring]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (a * N)])
    (inv_pos.mpr (neg_pos.mpr ha)).le).trans_eq (mul_one _)

namespace BiContinuousSemigroup

variable {S : SaksSpace 𝕜 X}

private def laplaceIntegrand (T : BiContinuousSemigroup S) (lam : ℝ) (x : X) (s : ℝ) : X :=
  algebraMap ℝ 𝕜 (Real.exp (-lam * s)) • T s.toNNReal x

private lemma laplaceIntegrand_continuousOn (T : BiContinuousSemigroup S) (lam : ℝ) (x : X) :
    ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (laplaceIntegrand T lam x s))
      (Ici 0) := by
  let _ : ContinuousSMul 𝕜 S.Coarse := S.isHausdorffLCS_coarse.toContinuousSMul
  have h_sc : Continuous fun s : ℝ ↦ algebraMap ℝ 𝕜 (Real.exp (-lam * s)) :=
    RCLike.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have h_orb : Continuous fun s : ℝ ↦ (toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal x) :
      S.Coarse) := (T.continuous_coarse_orbit x).comp continuous_real_toNNReal
  exact (h_sc.smul h_orb).continuousOn.congr fun s _ ↦ by
    change algebraMap ℝ 𝕜 _ • toWithLinTop 𝕜 S.coarseTopology _ = _; rw [← map_smul]; rfl

private lemma laplaceIntegrand_isBounded (T : BiContinuousSemigroup S) (lam : ℝ) (x : X)
    {N : ℝ} : Bornology.IsBounded (laplaceIntegrand T lam x '' Icc 0 N) := by
  obtain ⟨M, ω, _, hexp⟩ := T.exp_bounded; refine isBounded_iff_forall_norm_le.mpr
    ⟨Real.exp (max (-lam) 0 * N) * (M * Real.exp (max ω 0 * N) * ‖x‖), fun _ ⟨s, hs, hs'⟩ ↦ ?_⟩
  rw [← hs']; dsimp only [laplaceIntegrand]
  rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul (le_max_left (-lam) 0) hs.2 hs.1
    (le_max_right (-lam) 0))) (((T _).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((hexp _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul (le_max_left ω 0)
      (by rw [Real.coe_toNNReal s hs.1]; exact hs.2) s.toNNReal.val_nonneg (le_max_right ω 0)))
      (by positivity))) (norm_nonneg x))) (norm_nonneg _) (Real.exp_pos _).le

private lemma laplaceIntegrand_norm_le (T : BiContinuousSemigroup S) {lam M ω : ℝ}
    (hbd : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ))) (x : X) {s : ℝ} (hs : 0 ≤ s) :
    ‖laplaceIntegrand T lam x s‖ ≤ M * ‖x‖ * Real.exp ((ω - lam) * s) := by
  dsimp only [laplaceIntegrand]
  rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le]
  have hT_bd := ((T s.toNNReal).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hbd s.toNNReal) (norm_nonneg x))
  rw [Real.coe_toNNReal s hs] at hT_bd
  have hexp : Real.exp (-lam * s) * Real.exp (ω * s) = Real.exp ((ω - lam) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  exact (mul_le_mul_of_nonneg_left hT_bd (Real.exp_pos _).le).trans_eq (by rw [← hexp]; ring)

private lemma laplaceIntegrand_cauchy [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S)
    {lam M ω : ℝ} (hlam : ω < lam) (hbd : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ))) (x : X) :
    CauchySeq (fun N : ℕ ↦ S.seqIntervalIntegral (laplaceIntegrand T lam x) 0 N) :=
  S.isCauchySeq_seqIntervalIntegral_tail (laplaceIntegrand_continuousOn T lam x)
    (fun _ hs ↦ laplaceIntegrand_norm_le T hbd x hs) (by fun_prop)
    (fun _ _ ↦ laplaceIntegrand_isBounded T lam x) (IntegrableOn.congr_set_ae
      ((integrableOn_exp_mul_Ioi (show ω - lam < 0 by linarith) 0).const_mul (M * ‖x‖))
      Ioi_ae_eq_Ici.symm)

private lemma laplaceIntegrand_integral_norm_le [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) {lam M ω : ℝ} (hM : 0 ≤ M) (hlam : ω < lam)
    (hbd : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ))) (x : X) (N : ℕ) :
    ‖S.seqIntervalIntegral (laplaceIntegrand T lam x) 0 N‖ ≤ M / (lam - ω) * ‖x‖ := by
  have h1 := S.norm_seqIntervalIntegral_le_integral_bound (Nat.cast_nonneg N)
    ((laplaceIntegrand_continuousOn T lam x).mono Icc_subset_Ici_self)
    (fun _ hs ↦ laplaceIntegrand_norm_le T hbd x hs.1) (by fun_prop)
  have h3 := integral_exp_mul_le (show ω - lam < 0 by linarith) (N := (N : ℝ))
  rw [neg_sub] at h3; rw [intervalIntegral.integral_const_mul (M * ‖x‖)] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left h3
    (mul_nonneg hM (norm_nonneg x))).trans_eq (by ring))

private def laplaceResolventOfType [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S)
    {lam ω : ℝ} (hω : T.HasType ω) (hlam : ω < lam) : X →L[𝕜] X :=
  let hω' := (BiContinuousSemigroup.hasType_iff T ω).mp hω
  let F (x : X) (N : ℕ) : X := S.seqIntervalIntegral (laplaceIntegrand T lam x) 0 N
  let hc (x : X) (N : ℕ) := (laplaceIntegrand_continuousOn T lam x).mono
    (Icc_subset_Ici_self : Icc 0 (N : ℝ) ⊆ Ici 0)
  let hb (x : X) (N : ℕ) := laplaceIntegrand_isBounded T lam x (N := (N : ℝ))
  have hlim (x : X) : Tendsto (F x) atTop (𝓝 (limUnder atTop (F x))) :=
    have h := cauchySeq_tendsto_of_complete (laplaceIntegrand_cauchy T hlam hω'.choose_spec.2 x)
    h.choose_spec.limUnder_eq ▸ h.choose_spec
  ({ toFun := fun x ↦ limUnder atTop (F x)
     map_add' := fun x y ↦ tendsto_nhds_unique (hlim (x + y)) (((hlim x).add (hlim y)).congr
       fun N ↦ (S.seqIntervalIntegral_add (Nat.cast_nonneg N) (hc x N) (hb x N) (hc y N) (hb y N)
         ).symm.trans (S.seqIntervalIntegral_congr (Nat.cast_nonneg N) fun _ _ ↦ by
           simp [laplaceIntegrand, smul_add]))
     map_smul' := fun c x ↦ tendsto_nhds_unique (hlim (c • x)) (((hlim x).const_smul c).congr
       fun N ↦ (S.seqIntervalIntegral_smul c (Nat.cast_nonneg N) (hc x N) (hb x N)
         ).symm.trans (S.seqIntervalIntegral_congr (Nat.cast_nonneg N) fun _ _ ↦ by
           simp [laplaceIntegrand, smul_comm c])) } : X →ₗ[𝕜] X).mkContinuous
    (hω'.choose / (lam - ω)) fun x ↦ le_of_tendsto ((hlim x).norm) (Eventually.of_forall fun N ↦
      laplaceIntegrand_integral_norm_le T (le_trans zero_le_one hω'.choose_spec.1) hlam
        hω'.choose_spec.2 x N)

/-- **Laplace resolvent** `∫₀^∞ e^{-λ s} T(s) ds` as a bounded linear operator on `(X, ‖·‖)` for
`λ > ω` when `T` has exponential type `ω` (and `0` otherwise). -/
def laplaceResolvent [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S) (lam : ℝ) :
    X →L[𝕜] X := by
  classical
  exact if h : ∃ ω, T.HasType ω ∧ ω < lam then
    laplaceResolventOfType T h.choose_spec.1 h.choose_spec.2 else 0

/-- Norm convergence of the truncated dyadic Laplace integrals to `T.laplaceResolvent lam x`
whenever `T` has exponential type `ω < lam`. -/
theorem laplaceResolvent_tendsto [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S) {lam ω : ℝ}
    (hω : T.HasType ω) (hlam : ω < lam) (x : X) :
    Tendsto (fun N : ℕ ↦ S.seqIntervalIntegral
        (fun s ↦ algebraMap ℝ 𝕜 (Real.exp (-lam * s)) • T s.toNNReal x) 0 N)
      atTop (𝓝 (T.laplaceResolvent lam x)) := by
  classical
  dsimp only [laplaceResolvent]; split_ifs with hex
  · obtain ⟨_, _, hbd⟩ := (BiContinuousSemigroup.hasType_iff T hex.choose).mp hex.choose_spec.1
    obtain ⟨_, hy⟩ := cauchySeq_tendsto_of_complete
      (laplaceIntegrand_cauchy T hex.choose_spec.2 hbd x)
    simp only [laplaceResolventOfType, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]; rwa [hy.limUnder_eq]
  · exact absurd ⟨ω, hω, hlam⟩ hex

/-- Pointwise evaluation of `T.laplaceResolvent lam x` as the norm limit of truncated Laplace
integrals whenever `T` has exponential type `ω < lam`. -/
theorem laplaceResolvent_apply [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S) {lam ω : ℝ}
    (hω : T.HasType ω) (hlam : ω < lam) (x : X) :
    T.laplaceResolvent lam x = limUnder atTop (fun N : ℕ ↦
      S.seqIntervalIntegral (fun s ↦ algebraMap ℝ 𝕜 (Real.exp (-lam * s)) • T s.toNNReal x)
        0 N) := (T.laplaceResolvent_tendsto hω hlam x).limUnder_eq.symm

/-- Operator norm bound `‖T.laplaceResolvent lam‖ ≤ M / (lam - ω)` whenever
`‖T t‖ ≤ M e^{ω t}` with `0 ≤ M` and `ω < lam`. -/
theorem norm_laplaceResolvent_le [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S)
    {lam M ω : ℝ} (hM : 0 ≤ M) (hlam : ω < lam)
    (hbd : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ))) :
    ‖T.laplaceResolvent lam‖ ≤ M / (lam - ω) := by
  have hω : T.HasType ω := (BiContinuousSemigroup.hasType_iff T ω).mpr ⟨max M 1, le_max_right M 1,
    fun t ↦ (hbd t).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.exp_pos _).le)⟩
  exact ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM (sub_pos.mpr hlam).le) fun x ↦
    le_of_tendsto (T.laplaceResolvent_tendsto hω hlam x).norm (Eventually.of_forall fun N ↦
      laplaceIntegrand_integral_norm_le T hM hlam hbd x N)

/-- **Laplace resolvent identity**: if `T` has exponential type `ω` and `ω < lam`, then
`T.laplaceResolvent lam` is the resolvent of `T.generator` at `algebraMap ℝ 𝕜 lam`. -/
theorem isResolventAt_generator_laplaceResolvent [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) {lam ω : ℝ} (hω : T.HasType ω) (hlam : ω < lam) :
    T.generator.IsResolventAt (algebraMap ℝ 𝕜 lam) (T.laplaceResolvent lam) := by
  obtain ⟨M, hM, hbd⟩ := (BiContinuousSemigroup.hasType_iff T ω).mp hω
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let R := T.laplaceResolvent lam; let μ : 𝕜 := algebraMap ℝ 𝕜 lam
  let g := laplaceIntegrand T lam; let e := toWithLinTop 𝕜 S.coarseTopology
  let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
  let _ : ContinuousSMul 𝕜 S.Coarse := S.isHausdorffLCS_coarse.toContinuousSMul
  have hgC (y : X) := laplaceIntegrand_continuousOn T lam y
  have hgB (y : X) (N : ℝ) : Bornology.IsBounded (g y '' Icc 0 N) :=
    laplaceIntegrand_isBounded T lam y
  have hshift_lim (y : X) (h : ℝ) (hh : 0 ≤ h) : T h.toNNReal (R y) =
      algebraMap ℝ 𝕜 (Real.exp (lam * h)) • (R y - S.seqIntervalIntegral (g y) 0 h) := by
    have hpt (s : ℝ) (hs : 0 ≤ s) :
        T h.toNNReal (g y s) = algebraMap ℝ 𝕜 (Real.exp (lam * h)) • g y (s + h) := by
      dsimp only [g, laplaceIntegrand]; rw [(T h.toNNReal).map_smul, ← T.map_add_apply,
        ← toNNReal_add_comm_left hs hh, smul_smul, ← RingHom.map_mul, ← Real.exp_add]
      congr 3; ring
    have hshift_eq (N : ℕ) : T h.toNNReal (S.seqIntervalIntegral (g y) 0 N) =
        algebraMap ℝ 𝕜 (Real.exp (lam * h)) • (S.seqIntervalIntegral (g y) 0 N +
          S.seqIntervalIntegral (g y) N (N + h) - S.seqIntervalIntegral (g y) 0 h) := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hCN : ContinuousOn (fun s ↦ e (g y s)) (Icc 0 (N + h)) :=
        (hgC y).mono Icc_subset_Ici_self
      have hadd_cont : ContinuousOn (fun s ↦ e (g y (s + h))) (Icc 0 N) :=
        (hgC y).comp (continuousOn_id.add continuousOn_const) fun _ hs ↦ add_nonneg hs.1 hh
      have hcomp_cont : ContinuousOn (fun s ↦ e (T h.toNNReal (g y s))) (Icc 0 N) :=
        ((continuousOn_const (c := algebraMap ℝ 𝕜 (Real.exp (lam * h)))).smul hadd_cont).congr
          fun s hs ↦ (congrArg e (hpt s hs.1)).trans (e.map_smul _ _)
      have hadj1 := S.seqIntervalIntegral_add_adjacent hh (by linarith : h ≤ N + h) hCN (hgB y _)
      have hadj2 :=
        S.seqIntervalIntegral_add_adjacent hN (by linarith : (N : ℝ) ≤ N + h) hCN (hgB y _)
      rw [S.clm_seqIntervalIntegral_of_seqContinuous (T h.toNNReal)
          (T.op_seqContinuous_mixed h.toNNReal) hN (hCN.mono (Icc_subset_Icc_right (by linarith)))
          (hgB y _) hcomp_cont,
        S.seqIntervalIntegral_congr hN (fun s hs ↦ hpt s hs.1), S.seqIntervalIntegral_smul _ hN
          hadd_cont ((hgB y (N + h)).subset <| by rintro _ ⟨s, hs, rfl⟩; exact ⟨s + h,
            ⟨add_nonneg hs.1 hh, by linarith [hs.2]⟩, rfl⟩),
        S.seqIntervalIntegral_comp_add_right hN ((hgC y).mono fun _ hs ↦
          (add_nonneg le_rfl hh).trans hs.1) ((hgB y (N + h)).subset (image_mono
            (Icc_subset_Icc_left (by linarith)))), zero_add]
      congr 1; rw [← hadj2] at hadj1; exact eq_sub_of_add_eq (by rw [add_comm, ← hadj1])
    have htail : Tendsto (fun N : ℕ ↦ S.seqIntervalIntegral (g y) N (N + h)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by
        simpa [add_sub_cancel_left, mul_assoc] using S.norm_seqIntervalIntegral_le
          (by linarith : (N : ℝ) ≤ N + h) ((hgC y).mono fun _ hs ↦
            (Nat.cast_nonneg N).trans hs.1) fun s hs ↦
          (laplaceIntegrand_norm_le T hbd y ((Nat.cast_nonneg N).trans hs.1)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.1
              (by linarith))) (mul_nonneg hM0 (norm_nonneg y))))
        (by simpa [mul_assoc] using ((Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop
          |>.const_mul_atTop_of_neg (by linarith : ω - lam < 0))).const_mul (M * ‖y‖)).const_mul
              h))
    have h2 := (((T.laplaceResolvent_tendsto hω hlam y).add htail).sub_const
      (S.seqIntervalIntegral (g y) 0 h)).const_smul (algebraMap ℝ 𝕜 (Real.exp (lam * h)))
    rw [add_zero] at h2; exact tendsto_nhds_unique (((T h.toNNReal).continuous.tendsto _).comp
      (T.laplaceResolvent_tendsto hω hlam y)) (h2.congr fun N ↦ (hshift_eq N).symm)
  have hshift_alg (y : X) {h : ℝ} (hh : 0 < h) : algebraMap ℝ 𝕜 h⁻¹ • (T h.toNNReal (R y) - R y) =
        algebraMap ℝ 𝕜 ((Real.exp (lam * h) - 1) / h) • R y - algebraMap ℝ 𝕜 (Real.exp (lam * h))
          • (algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral (g y) 0 h) := by
    rw [hshift_lim y h hh.le]; simp only [smul_sub, smul_smul, ← RingHom.map_mul]
    rw [mul_comm (Real.exp (lam * h)) h⁻¹, show h⁻¹ * Real.exp (lam * h) =
      (Real.exp (lam * h) - 1) / h + h⁻¹ by field_simp; ring, RingHom.map_add, add_smul]; abel
  have hlim (y : X) : Tendsto (fun h : ℝ ↦ algebraMap ℝ 𝕜 h⁻¹ • (T h.toNNReal (R y) - R y))
      (𝓝[>] 0) (@nhds X S.coarseTopology (μ • R y - y)) := by
    have h_avg0 : Tendsto (fun h : ℝ ↦ e (algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral (g y) 0 h))
        (𝓝[>] 0) (𝓝 (e (g y 0))) :=
      tendsto_inv_smul_seqIntervalIntegral_coarse S (hgC y) (fun N _ ↦ hgB y N)
    have h_avg : Tendsto (fun h : ℝ ↦ e (algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral (g y) 0 h))
        (𝓝[>] 0) (𝓝 (e y)) := by
      rwa [show g y 0 = y by simp [g, laplaceIntegrand, Real.toNNReal_zero]] at h_avg0
    have hexp_lim : Tendsto (fun h : ℝ ↦ (Real.exp (lam * h) - 1) / h) (𝓝[>] 0) (𝓝 lam) := by
      simpa [slope, vsub_eq_sub, zero_add, div_eq_inv_mul] using
        (((Real.hasDerivAt_exp (lam * 0)).comp 0 ((hasDerivAt_id 0).const_mul lam)).congr_deriv
          (by simp)).tendsto_slope_zero_right
    have hexp_val : Tendsto (fun h : ℝ ↦ Real.exp (lam * h)) (𝓝[>] 0) (𝓝 1) :=
      ((Continuous.tendsto (f := fun h : ℝ ↦ Real.exp (lam * h)) (by fun_prop) 0).mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
    have h1 := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto _ |>.comp hexp_lim).smul_const
      (e (R y))
    have h2 := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 1 |>.comp hexp_val).smul h_avg
    rw [RCLike.ofReal_one, one_smul] at h2
    change Tendsto (fun h ↦ e (algebraMap ℝ 𝕜 h⁻¹ • (T h.toNNReal (R y) - R y)))
      (𝓝[>] 0) (𝓝 (e (μ • R y - y))); rw [map_sub, map_smul]
    refine (h1.sub h2).congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← RCLike.algebraMap_eq_ofReal, ← map_smul e, ← map_smul e, ← map_sub e, hshift_alg y hh]
  have hmem_dom (y : X) : R y ∈ T.generator.domain := by
    refine (T.mem_generator_domain_iff _).mpr ⟨⟨μ • R y - y, hlim y⟩, isBounded_iff_forall_norm_le
      |>.mpr ⟨(|lam| * Real.exp |lam|) * ‖R y‖ + Real.exp |lam| * (M * ‖y‖), ?_⟩⟩
    rintro _ ⟨h, hh, rfl⟩; have hh0 : 0 < h := hh.1; dsimp only; rw [hshift_alg y hh0]
    have hbd1 : ‖algebraMap ℝ 𝕜 ((Real.exp (lam * h) - 1) / h) • R y‖ ≤
        (|lam| * Real.exp |lam|) * ‖R y‖ := by
      rw [norm_smul, norm_algebraMap', Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_exp_mul_sub_one_div_le lam hh) (norm_nonneg _)
    have hbd_int : ‖S.seqIntervalIntegral (g y) 0 h‖ ≤ h * (M * ‖y‖) := by
      simpa [sub_zero] using S.norm_seqIntervalIntegral_le hh0.le
        ((hgC y).mono Icc_subset_Ici_self) fun s hs ↦ (laplaceIntegrand_norm_le T hbd y hs.1
          ).trans (mul_le_of_le_one_right (mul_nonneg hM0 (norm_nonneg y))
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)))
    have hbd2 : ‖algebraMap ℝ 𝕜 (Real.exp (lam * h)) • (algebraMap ℝ 𝕜 h⁻¹ •
        S.seqIntervalIntegral (g y) 0 h)‖ ≤ Real.exp |lam| * (M * ‖y‖) := by
      rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul,
        norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh0)]
      exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos hh0]; exact mul_le_of_le_one_right (abs_nonneg lam) hh.2)))
        ((mul_le_mul_of_nonneg_left hbd_int (inv_pos.mpr hh0).le).trans_eq
          (inv_mul_cancel_left₀ hh0.ne' _)) (by positivity) (Real.exp_pos _).le
    exact (norm_sub_le _ _).trans (add_le_add hbd1 hbd2)
  refine ⟨hmem_dom, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [(T.generator_eq_iff ⟨R y, hmem_dom y⟩ (μ • R y - y)).mpr (hlim y)]; abel
  · let z : X := μ • (x : X) - T.generator x
    let F : ℝ → X := g (x : X); let f : ℝ → X := fun s ↦ -g z s
    have hf_cont (N : ℕ) : ContinuousOn (fun s ↦ e (f s)) (Icc 0 N) :=
      (ContinuousOn.neg ((hgC _).mono Icc_subset_Ici_self)).congr fun s _ ↦
        (e.map_neg (g _ s)).symm
    have hf_bdd (N : ℕ) : Bornology.IsBounded (f '' Icc 0 N) := by
      obtain ⟨C, hC⟩ := (hgB z N).exists_norm_le
      exact isBounded_iff_forall_norm_le.mpr ⟨C, fun _ ⟨s, hs, hs'⟩ ↦
        hs' ▸ by simpa [f] using hC _ (mem_image_of_mem _ hs)⟩
    have hderiv (N : ℕ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) N) : Tendsto (fun h : ℝ ↦
        algebraMap ℝ 𝕜 h⁻¹ • (F (s + h) - F s)) (𝓝[>] 0) (@nhds X S.coarseTopology (f s)) := by
      obtain ⟨hdom_s, hAs⟩ := T.map_mem_generator_domain s.toNNReal x
      have hT_lim : Tendsto (fun h : ℝ ↦ e (algebraMap ℝ 𝕜 h⁻¹ • (T h.toNNReal
          (T s.toNNReal (x : X)) - T s.toNNReal (x : X)))) (𝓝[>] 0)
          (𝓝 (e (T s.toNNReal (T.generator x)))) :=
        hAs ▸ T.tendsto_generator ⟨T s.toNNReal (x : X), hdom_s⟩
      have hexp_c : Tendsto (fun h : ℝ ↦ Real.exp (-lam * (s + h)))
          (𝓝[>] 0) (𝓝 (Real.exp (-lam * s))) := ((Continuous.tendsto
        (f := fun h : ℝ ↦ Real.exp (-lam * (s + h))) (by fun_prop) 0).mono_left
          nhdsWithin_le_nhds).trans_eq (by simp)
      have hexp_d : Tendsto (fun h : ℝ ↦ (Real.exp (-lam * (s + h)) - Real.exp (-lam * s)) / h)
          (𝓝[>] 0) (𝓝 (-lam * Real.exp (-lam * s))) := by
        have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * s)) s :=
          ((Real.hasDerivAt_exp (-lam * s)).comp s
            ((hasDerivAt_id s).const_mul (-lam))).congr_deriv (by rw [mul_one, mul_comm])
        simpa [slope, vsub_eq_sub, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      have he_eq : algebraMap ℝ 𝕜 (Real.exp (-lam * s)) • e (T s.toNNReal (T.generator x)) +
          algebraMap ℝ 𝕜 (-lam * Real.exp (-lam * s)) • e (T s.toNNReal (x : X)) = e (f s) := by
        rw [← e.map_smul, ← e.map_smul, ← e.map_add]; congr 1
        dsimp only [f, g, laplaceIntegrand, z, μ]
        rw [(T s.toNNReal).map_sub, (T s.toNNReal).map_smul, smul_sub, smul_smul,
          ← RingHom.map_mul, show -lam * Real.exp (-lam * s) = -(Real.exp (-lam * s) * lam) by
            ring, RingHom.map_neg, neg_smul]; abel
      change Tendsto (fun h ↦ e (algebraMap ℝ 𝕜 h⁻¹ • (F (s + h) - F s))) (𝓝[>] 0) (𝓝 (e (f s)))
      rw [← he_eq]; refine ((((RCLike.continuous_ofReal (K := 𝕜)).tendsto _ |>.comp hexp_c).smul
        hT_lim).add (((RCLike.continuous_ofReal (K := 𝕜)).tendsto _ |>.comp hexp_d).smul_const
          (e (T s.toNNReal (x : X))))).congr'
        (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
      rw [← e.map_smul, ← e.map_smul, ← e.map_add]; congr 1; dsimp only [F, g, laplaceIntegrand]
      rw [show T (s + h).toNNReal (x : X) = T h.toNNReal (T s.toNNReal (x : X)) by
        rw [← T.map_add_apply, toNNReal_add_comm_left hs.1.le hh.le]]
      simp only [Function.comp_apply, ← RCLike.algebraMap_eq_ofReal, div_eq_mul_inv, sub_mul,
        RingHom.map_sub, sub_smul, smul_sub, smul_smul, ← RingHom.map_mul]
      rw [mul_comm h⁻¹ (Real.exp (-lam * (s + h))), mul_comm h⁻¹ (Real.exp (-lam * s))]; abel
    have hftc (N : ℕ) : S.seqIntervalIntegral (g z) 0 N = (x : X) - F N := by
      have h1 := S.seqIntervalIntegral_eq_sub_of_hasDeriv_right (Nat.cast_nonneg N)
        ((hgC _).mono Icc_subset_Ici_self) (hf_cont N) (hf_bdd N) (hderiv N)
      have hneg := S.seqIntervalIntegral_smul (-1 : 𝕜) (Nat.cast_nonneg N)
        ((hgC z).mono Icc_subset_Ici_self) (hgB z N)
      have hcongr : S.seqIntervalIntegral (fun s ↦ (-1 : 𝕜) • g z s) 0 N =
          S.seqIntervalIntegral f 0 N :=
        S.seqIntervalIntegral_congr (Nat.cast_nonneg N) fun s _ ↦ by simp [f]
      have hF0 : F 0 = (x : X) := by simp [F, g, laplaceIntegrand, Real.toNNReal_zero]
      change S.seqIntervalIntegral f 0 N = F N - F 0 at h1; rw [hF0] at h1
      rw [neg_one_smul, hcongr, h1] at hneg
      rw [← neg_neg (S.seqIntervalIntegral _ 0 N), ← hneg]; abel
    have hFN : Tendsto (fun N : ℕ ↦ F N) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ laplaceIntegrand_norm_le T hbd (x : X) (Nat.cast_nonneg N))
        (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop
          |>.const_mul_atTop_of_neg (by linarith : ω - lam < 0))).const_mul (M * ‖(x : X)‖)))
    have hlim_sub : Tendsto (fun N : ℕ ↦ (x : X) - F N) atTop (𝓝 (x : X)) := by
      simpa using tendsto_const_nhds.sub hFN
    exact tendsto_nhds_unique (T.laplaceResolvent_tendsto hω hlam _)
      (hlim_sub.congr fun N ↦ (hftc N).symm)

/-- If `T` has exponential type `ω < lam`, then
`algebraMap ℝ 𝕜 lam ∈ T.generator.continuousResolventSet`. -/
theorem mem_resolventSet_generator [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S)
    {lam ω : ℝ} (hω : T.HasType ω) (hlam : ω < lam) :
    algebraMap ℝ 𝕜 lam ∈ T.generator.continuousResolventSet :=
  (T.isResolventAt_generator_laplaceResolvent hω hlam).mem_continuousResolventSet

/-- For `T` of exponential type `ω < lam`, `T.generator.resolvent (algebraMap ℝ 𝕜 lam)` equals
`T.laplaceResolvent lam`. -/
theorem generator_resolvent_eq_laplaceResolvent [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) {lam ω : ℝ} (hω : T.HasType ω) (hlam : ω < lam) :
    T.generator.resolvent (algebraMap ℝ 𝕜 lam) = T.laplaceResolvent lam :=
  LinearPMap.resolvent_eq_of_isResolventAt (T.isResolventAt_generator_laplaceResolvent hω hlam)

/-- Operator norm bound `‖T.generator.resolvent (algebraMap ℝ 𝕜 lam)‖ ≤ M / (lam - ω)` whenever
`‖T t‖ ≤ M e^{ω t}` with `0 ≤ M` and `ω < lam`. -/
theorem norm_generator_resolvent_le [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S)
    {lam M ω : ℝ} (hM : 0 ≤ M) (hlam : ω < lam)
    (hbd : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * (t : ℝ))) :
    ‖T.generator.resolvent (algebraMap ℝ 𝕜 lam)‖ ≤ M / (lam - ω) := by
  have hω : T.HasType ω := (BiContinuousSemigroup.hasType_iff T ω).mpr ⟨max M 1, le_max_right M 1,
    fun t ↦ (hbd t).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.exp_pos _).le)⟩
  rw [T.generator_resolvent_eq_laplaceResolvent hω hlam]
  exact T.norm_laplaceResolvent_le hM hlam hbd

/-- The generator of a bi-continuous contraction semigroup is norm-dissipative on `(X, ‖·‖)`. -/
theorem isNormDissipative_generator_of_isContraction [IsSeqComplete S.Mixed]
    {T : BiContinuousSemigroup S} (hT : T.IsContraction) : T.generator.IsNormDissipative :=
  LinearPMap.isNormDissipative_of_forall_mem_resolventSet_norm_le
    (fun _ hlam ↦ T.mem_resolventSet_generator hT.hasType_zero hlam) fun lam hlam ↦ by
      simpa [sub_zero, one_div] using T.norm_generator_resolvent_le (ω := 0) (M := 1)
        zero_le_one hlam fun t ↦ by simpa using (isContraction_iff T).mp hT t

/-- **Dissipativity of contractive generators**: if `T` is a contraction bi-continuous semigroup
and `Γ` is a set of `υ`-continuous seminorms (for a topology `υ` receiving `S.mixedTopology`-
convergent sequences) that are contracted by `T(t)`, then `T.generator` is `Γ`-dissipative. -/
theorem isSeminormDissipative_generator_of_contractive [IsSeqComplete S.Mixed]
    {T : BiContinuousSemigroup S} (hT : T.IsContraction) {υ : TopologicalSpace X}
    (hseq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X S.mixedTopology x) → Tendsto u atTop (@nhds X υ x))
    {Γ : Set (Seminorm 𝕜 X)} (hΓ_cont : ∀ p ∈ Γ, @Continuous X ℝ υ _ p)
    (hT_contr : ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : X, p (T t x) ≤ p x) :
    T.generator.IsSeminormDissipative Γ := by
  let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
  let _ : ContinuousSMul 𝕜 S.Mixed := S.isHausdorffLCS_mixed.toContinuousSMul
  rw [LinearPMap.isSeminormDissipative_iff]; intro lam hlam x p hp
  have hres := T.mem_resolventSet_generator hT.hasType_zero hlam
  have hp_seq (u : ℕ → X) (z : X) (hu : Tendsto u atTop (@nhds X S.mixedTopology z)) :
      Tendsto (fun n ↦ p (u n)) atTop (𝓝 (p z)) :=
    ((show Continuous (p.comp (toWithLinTop 𝕜 υ).symm.toLinearMap) from hΓ_cont p hp).tendsto
      (toWithLinTop 𝕜 υ z)).comp (hseq u z hu)
  have hR_le (y : X) : p (T.laplaceResolvent lam y) ≤ lam⁻¹ * p y := by
    have hpf_cont : Continuous (fun s : ℝ ↦ p (laplaceIntegrand T lam y s)) :=
      SeqContinuous.continuous fun {s} {s₀} hs ↦ by
        have horb_m : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (T (s n).toNNReal y)) atTop
            (𝓝 (toWithLinTop 𝕜 S.mixedTopology (T s₀.toNNReal y))) :=
          S.tendsto_mixedTopology_iff.mpr ⟨isBounded_iff_forall_norm_le.mpr ⟨‖y‖, by
              rintro _ ⟨n, rfl⟩; exact ((T _).le_opNorm y).trans
                (mul_le_of_le_one_left (norm_nonneg y) ((isContraction_iff T).mp hT _))⟩,
            (((T.continuous_coarse_orbit y).comp continuous_real_toNNReal).tendsto s₀).comp hs⟩
        have hsc := (Continuous.tendsto (f := fun r : ℝ ↦
          algebraMap ℝ 𝕜 (Real.exp (-lam * r))) (by fun_prop) s₀).comp hs
        exact hp_seq _ _ ((hsc.smul horb_m).congr fun n ↦
          (map_smul (toWithLinTop 𝕜 S.mixedTopology) _ _).symm)
    refine le_of_tendsto (hp_seq _ _ ((T.laplaceResolvent_tendsto hT.hasType_zero hlam y
      ).mono_right (nhds_mono S.norm_le_mixed))) (Eventually.of_forall fun N ↦ ?_)
    have hint := S.seminorm_seqIntervalIntegral_le_of_seqContinuous (Nat.cast_nonneg N) p hp_seq
      ((laplaceIntegrand_continuousOn T lam y).mono Icc_subset_Ici_self)
      (laplaceIntegrand_isBounded T lam y) hpf_cont.continuousOn
    have hmono : ∫ s in (0 : ℝ)..N, p (laplaceIntegrand T lam y s) ≤
        p y * ∫ s in (0 : ℝ)..N, Real.exp (-lam * s) := by
      rw [← intervalIntegral.integral_const_mul (p y)]
      refine intervalIntegral.integral_mono_on (Nat.cast_nonneg N)
        (hpf_cont.intervalIntegrable 0 N) ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 N) fun s _ ↦ ?_
      dsimp only [laplaceIntegrand]; rw [map_smul_eq_mul, norm_algebraMap',
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hT_contr s.toNNReal p hp y) (Real.exp_pos _).le
    have hexp := neg_neg lam ▸ integral_exp_mul_le (show -lam < 0 by linarith) (N := (N : ℝ))
    exact ((hint.trans hmono).trans (mul_le_mul_of_nonneg_left hexp (apply_nonneg p y))).trans_eq
      (mul_comm _ _)
  simpa [← T.generator_resolvent_eq_laplaceResolvent hT.hasType_zero hlam,
    T.generator.resolvent_smul_sub_apply hres x, mul_inv_cancel_left₀ hlam.ne'] using
    mul_le_mul_of_nonneg_left (hR_le (algebraMap ℝ 𝕜 lam • (x : X) - T.generator x)) hlam.le

end BiContinuousSemigroup
end LaplaceResolvent

/-! ### 3. Compatibility with Locally Convex Semigroup Generators on `S.Mixed` -/

section LCSemigroupCompatibility

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {S : SaksSpace 𝕜 X}

/-- Without assuming `S.Mixed` is C-sequential, the generator of the bi-continuous semigroup
induced by a locally sequentially equicontinuous `LCSemigroup 𝕜 S.Mixed` coincides (via
`(toWithLinTop 𝕜 S.mixedTopology).symm`) with `U.lcGenerator`. -/
theorem LCSemigroup.generator_toBiContinuousSemigroup [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {U : LCSemigroup 𝕜 S.Mixed} (hU : U.IsLocallySeqEquicontinuous) :
    (U.toBiContinuousSemigroup hU).generator =
      PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.mixedTopology).symm U.lcGenerator := by
  let T := U.toBiContinuousSemigroup hU; let e := toWithLinTop 𝕜 S.mixedTopology
  have hpt (x : X) (t : ℝ) : e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) =
      t⁻¹ • (U t.toNNReal (e x) - e x) := by
    rw [map_smul, map_sub, algebraMap_smul, U.toBiContinuousSemigroup_apply hU,
      toWithLinTop_apply_symm]
  ext x
  · rw [T.mem_generator_domain_iff_tendsto_mixed, PaperLib.LinearPMap.mem_conj_domain,
      U.mem_lcGenerator_domain_iff]; simp only [LinearEquiv.symm_symm]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨e y, hy.congr (hpt x)⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, ?_⟩⟩
    change Tendsto (fun t : ℝ ↦ e _) (𝓝[>] 0) (𝓝 (e (e.symm y)))
    rw [toWithLinTop_apply_symm]; exact hy.congr fun t ↦ (hpt x t).symm
  · rename_i hx₁ hx₂
    have hx₂' : e x ∈ U.lcGenerator.domain := by
      simpa using PaperLib.LinearPMap.mem_conj_domain.mp hx₂
    rw [PaperLib.LinearPMap.conj_apply]; refine (T.generator_eq_iff ⟨x, hx₁⟩ _).mpr ?_
    have hU := (U.tendsto_lcGenerator ⟨e x, hx₂'⟩).congr fun t ↦ (hpt x t).symm
    rw [← toWithLinTop_apply_symm 𝕜 S.mixedTopology (U.lcGenerator ⟨e x, hx₂'⟩)] at hU
    exact hU.mono_right (nhds_mono S.mixed_le_coarse)

end LCSemigroupCompatibility

/-! ### 4. Yosida Approximations and the Bi-Continuous Lumer--Phillips Theorems -/

section YosidaGeneration

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

omit [RCLike 𝕜] [NormedSpace 𝕜 X] [CompleteSpace X] in
private lemma continuous_seminorm_of_le_const_real {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (p : Seminorm ℝ Y) {C : ℝ} (hp : ∀ y : Y, p y ≤ C * ‖y‖) : Continuous p :=
  Seminorm.continuous (r := 1) (Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity :
    (0 : ℝ) < (max C 0 + 1)⁻¹)) fun y hy ↦ by
      rw [Seminorm.mem_ball_zero]; rw [Metric.mem_ball, dist_zero_right] at hy
      exact ((hp y).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
        (norm_nonneg y))).trans_lt ((mul_lt_mul_of_pos_left hy (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))))

omit [RCLike 𝕜] [NormedSpace 𝕜 X] [CompleteSpace X] in
private lemma real_seminorm_intervalIntegral_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {g : ℝ → Y} {a b C : ℝ} (hab : a ≤ b)
    (hg_cont : Continuous g) (p : Seminorm ℝ Y) (hp_bd : ∀ y : Y, p y ≤ C * ‖y‖) :
    p (∫ s in a..b, g s) ≤ ∫ s in a..b, p (g s) := by
  let w : Y := ∫ s in a..b, g s; by_cases hpw : p w = 0
  · exact hpw.le.trans (intervalIntegral.integral_nonneg hab fun s _ ↦ apply_nonneg p (g s))
  · have hw0 : w ≠ 0 := fun h ↦ hpw (by simp [h])
    let S : Submodule ℝ Y := Submodule.span ℝ {w}
    let φ : ℝ ≃ₗ[ℝ] S := LinearEquiv.ofBijective ((LinearMap.toSpanSingleton ℝ Y w).codRestrict
      S fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) ⟨fun _ _ h ↦
        smul_left_injective ℝ hw0 (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦
          let ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy; ⟨r, Subtype.ext hr⟩⟩
    let f : Module.Dual ℝ S := (p w • LinearMap.id (R := ℝ) (M := ℝ)).comp φ.symm.toLinearMap
    obtain ⟨Ψ, hΨ_ext, hΨ_bd⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm_real S f
      (continuous_seminorm_of_le_const_real p hp_bd) fun y ↦ by
        have hy : (φ (φ.symm y) : Y) = (y : Y) := congrArg Subtype.val (φ.apply_symm_apply y)
        simpa [f] using ((mul_comm (p w) (φ.symm y)).trans_le (mul_le_mul_of_nonneg_right
          (le_abs_self _) (apply_nonneg p w))).trans_eq
          (by rw [← Real.norm_eq_abs, ← map_smul_eq_mul, ← hy]; rfl)
    have hΨw : Ψ w = p w := by
      have hwS : w ∈ S := Submodule.subset_span (Set.mem_singleton w)
      change Ψ (⟨w, hwS⟩ : S) = p w; rw [hΨ_ext ⟨w, hwS⟩]
      simpa [f] using congrArg (p w * ·) ((congrArg φ.symm
        (Subtype.ext (one_smul ℝ w))).symm.trans (φ.symm_apply_apply 1))
    rw [show p (∫ s in a..b, g s) = Ψ w from hΨw.symm,
      ← Ψ.intervalIntegral_comp_comm (hg_cont.intervalIntegrable a b)]
    exact intervalIntegral.integral_mono_on hab
      ((Ψ.continuous.comp hg_cont).intervalIntegrable a b)
      (((continuous_seminorm_of_le_const_real p hp_bd).comp hg_cont).intervalIntegrable a b)
      fun s _ ↦ (le_abs_self _).trans (hΨ_bd _)

omit [CompleteSpace X] in
private def clmRestrictR [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    (X →L[𝕜] X) →L[ℝ] (X →L[ℝ] X) :=
  (ContinuousLinearMap.restrictScalarsIsometry 𝕜 X X ℝ ℝ).toContinuousLinearMap

private def yosidaExp (A : X →ₗ.[𝕜] X) (n : ℕ) (t : ℝ) : X →L[𝕜] X :=
  NormedSpace.exp (algebraMap ℝ 𝕜 t • A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1)))

omit [CompleteSpace X] in
private lemma yosidaExp_zero (A : X →ₗ.[𝕜] X) (n : ℕ) : yosidaExp A n 0 = 1 := by simp [yosidaExp]

private lemma yosidaExp_add (A : X →ₗ.[𝕜] X) (n : ℕ) (s t : ℝ) :
    yosidaExp A n (s + t) = yosidaExp A n s * yosidaExp A n t := by
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 (X →L[𝕜] X)
  dsimp only [yosidaExp]; rw [RingHom.map_add, add_smul]; exact NormedSpace.exp_add_of_commute
    (Commute.smul_left (Commute.smul_right (Commute.refl _) _) _)

private lemma yosidaExp_eq_exp_smul_resolvent (A : X →ₗ.[𝕜] X) (n : ℕ) (t : ℝ) :
    yosidaExp A n t = algebraMap ℝ 𝕜 (Real.exp (-(((n : ℝ) + 1) * t))) • NormedSpace.exp
      (algebraMap ℝ 𝕜 (t * ((n : ℝ) + 1) ^ 2) • A.resolvent (algebraMap ℝ 𝕜 ((n : ℝ) + 1))) := by
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 (X →L[𝕜] X)
  let lam : ℝ := (n : ℝ) + 1; let μ : 𝕜 := algebraMap ℝ 𝕜 lam
  have hdecomp : algebraMap ℝ 𝕜 t • A.yosidaApproximation μ = algebraMap ℝ 𝕜 (t * lam ^ 2) •
      A.resolvent μ + algebraMap ℝ 𝕜 (-(lam * t)) • (1 : X →L[𝕜] X) := by
    rw [LinearPMap.yosidaApproximation_def, smul_sub, smul_smul, smul_smul, ← RingHom.map_pow,
      ← RingHom.map_mul, ← RingHom.map_mul, RingHom.map_neg, neg_smul, sub_eq_add_neg,
      show t * lam = lam * t from mul_comm t lam]
  have hexp_one : NormedSpace.exp (algebraMap ℝ 𝕜 (-(lam * t)) • (1 : X →L[𝕜] X)) =
      algebraMap ℝ 𝕜 (Real.exp (-(lam * t))) • (1 : X →L[𝕜] X) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal, RCLike.exp_ofReal]
  dsimp only [yosidaExp]; rw [hdecomp, NormedSpace.exp_add_of_commute
    ((Commute.one_right _).smul_left _ |>.smul_right _), hexp_one, mul_smul_comm, mul_one]

private lemma norm_yosidaExp_le {A : X →ₗ.[𝕜] X}
    (hres_norm : ∀ lam : ℝ, 0 < lam → ‖A.resolvent (algebraMap ℝ 𝕜 lam)‖ ≤ lam⁻¹)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖yosidaExp A n t‖ ≤ 1 := by
  let lam : ℝ := (n : ℝ) + 1; have hlam : 0 < lam := by positivity
  have hexp_bd : ‖NormedSpace.exp (algebraMap ℝ 𝕜 (t * lam ^ 2) •
      A.resolvent (algebraMap ℝ 𝕜 lam))‖ ≤ Real.exp (lam * t) := by
    refine (TauCeti.norm_exp_smul_le (𝕜 := 𝕜) ContinuousLinearMap.norm_id_le
      (A.resolvent (algebraMap ℝ 𝕜 lam)) (algebraMap ℝ 𝕜 (t * lam ^ 2))).trans
      (Real.exp_le_exp.mpr ?_)
    rw [norm_algebraMap', Real.norm_of_nonneg (mul_nonneg ht (sq_nonneg lam))]
    exact (mul_le_mul_of_nonneg_right (hres_norm lam hlam) (mul_nonneg ht (sq_nonneg lam))
      ).trans_eq (by field_simp)
  rw [yosidaExp_eq_exp_smul_resolvent, norm_smul, norm_algebraMap',
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left hexp_bd (Real.exp_pos _).le).trans_eq
    (by dsimp only [lam]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

omit [CompleteSpace X] in
private lemma seminorm_pow_resolvent_le {A : X →ₗ.[𝕜] X} {Γ : Set (Seminorm 𝕜 X)}
    (hA : A.IsSeminormDissipative Γ) {lam : ℝ} (hlam : 0 < lam)
    (hres : algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet) {p : Seminorm 𝕜 X} (hp : p ∈ Γ)
    (k : ℕ) (x : X) :
    p (((A.resolvent (algebraMap ℝ 𝕜 lam)) ^ k) x) ≤ (lam⁻¹) ^ k * p x := by
  induction k generalizing x with | zero => simp | succ k ih =>
    rw [show ((A.resolvent (algebraMap ℝ 𝕜 lam)) ^ (k + 1)) x = A.resolvent (algebraMap ℝ 𝕜 lam)
      (((A.resolvent (algebraMap ℝ 𝕜 lam)) ^ k) x) by rw [pow_succ']; rfl, pow_succ', mul_assoc]
    exact (hA.resolvent_seminorm_le hlam hres hp _).trans
      (mul_le_mul_of_nonneg_left (ih x) (inv_nonneg.mpr hlam.le))

omit [CompleteSpace X] in
private lemma seminorm_sum_le (p : Seminorm 𝕜 X) (s : Finset ℕ) (f : ℕ → X) :
    p (∑ k ∈ s, f k) ≤ ∑ k ∈ s, p (f k) := s.induction (by simp) fun _ _ ha ih ↦ by
  simpa [Finset.sum_insert ha] using (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

private lemma seminorm_yosidaExp_le {A : X →ₗ.[𝕜] X} {Γ : Set (Seminorm 𝕜 X)}
    (hA : A.IsSeminormDissipative Γ) (hres : ∀ lam : ℝ, 0 < lam → algebraMap ℝ 𝕜 lam ∈
      A.continuousResolventSet) (hp_norm : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {p : Seminorm 𝕜 X} (hp : p ∈ Γ) (x : X) : p (yosidaExp A n t x) ≤ p x := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let lam : ℝ := (n : ℝ) + 1; have hlam : 0 < lam := by positivity
  let B : X →L[𝕜] X := algebraMap ℝ 𝕜 (t * lam ^ 2) • A.resolvent (algebraMap ℝ 𝕜 lam)
  have hsum_x := ((NormedSpace.expSeries_hasSum_exp (𝕂 := 𝕜) B).congr_fun fun k ↦
    (NormedSpace.expSeries_apply_eq (𝕂 := 𝕜) B k).symm).map (ContinuousLinearMap.apply 𝕜 X x)
    (ContinuousLinearMap.apply 𝕜 X x).continuous
  have hp_cont : Continuous p := continuous_seminorm_of_le_const_real (p.restrictScalars ℝ)
    fun y ↦ (hp_norm p hp y).trans_eq (one_mul _).symm
  have h_real_sum : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, (Nat.factorial k : ℝ)⁻¹ *
      (lam * t) ^ k) * p x) atTop (𝓝 (Real.exp (lam * t) * p x)) :=
    (((congrFun Real.exp_eq_exp_ℝ (lam * t) ▸ NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ)
      (lam * t)).congr_fun fun k ↦ by
        rw [NormedSpace.expSeries_apply_eq, smul_eq_mul]).tendsto_sum_nat).mul_const (p x)
  have hle_partial (N : ℕ) : p (∑ k ∈ Finset.range N, (((Nat.factorial k : 𝕜)⁻¹) • B ^ k) x) ≤
      (∑ k ∈ Finset.range N, (Nat.factorial k : ℝ)⁻¹ * (lam * t) ^ k) * p x := by
    rw [Finset.sum_mul]; refine (seminorm_sum_le p _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hpow : B ^ k = algebraMap ℝ 𝕜 ((t * lam ^ 2) ^ k) •
        (A.resolvent (algebraMap ℝ 𝕜 lam)) ^ k := by rw [smul_pow, ← RingHom.map_pow]
    change p (((Nat.factorial k : 𝕜)⁻¹) • (B ^ k) x) ≤ _
    rw [hpow, smul_apply, map_smul_eq_mul, map_smul_eq_mul, norm_inv, RCLike.norm_natCast,
      norm_algebraMap', Real.norm_of_nonneg (pow_nonneg (mul_nonneg ht (sq_nonneg lam)) k)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (seminorm_pow_resolvent_le hA hlam
      (hres lam hlam) hp k x) (pow_nonneg (mul_nonneg ht (sq_nonneg lam)) k))
      (by positivity)).trans_eq (by rw [← mul_assoc ((t * lam ^ 2) ^ k), ← mul_pow,
        show (t * lam ^ 2) * lam⁻¹ = lam * t by field_simp, mul_assoc])
  rw [yosidaExp_eq_exp_smul_resolvent, smul_apply, map_smul_eq_mul, norm_algebraMap',
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto ((hp_cont.tendsto _).comp
    hsum_x.tendsto_sum_nat) h_real_sum (Eventually.of_forall hle_partial))
    (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul])

private lemma hasDerivAt_yosidaExp (A : X →ₗ.[𝕜] X) (n : ℕ) (t : ℝ) :
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    HasDerivAt (fun u : ℝ ↦ yosidaExp A n u)
      (yosidaExp A n t * A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1))) t := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  let _ : NormedAlgebra ℝ (X →L[𝕜] X) := NormedAlgebra.restrictScalars ℝ 𝕜 (X →L[𝕜] X)
  let _ : IsScalarTower ℝ 𝕜 (X →L[𝕜] X) := IsScalarTower.restrictScalars ℝ 𝕜 (X →L[𝕜] X)
  exact ((hasDerivAt_exp_smul_const (𝕂 := ℝ)
    (A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1))) t).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only [yosidaExp]; rw [algebraMap_smul])).congr_deriv
    (by dsimp only [yosidaExp]; rw [algebraMap_smul])

private lemma continuous_yosidaExp (A : X →ₗ.[𝕜] X) (n : ℕ) :
    Continuous (fun t : ℝ ↦ yosidaExp A n t) :=
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_yosidaExp A n t).continuousAt

private lemma continuous_yosidaExp_apply (A : X →ₗ.[𝕜] X) (n : ℕ) (y : X) :
    Continuous (fun t : ℝ ↦ yosidaExp A n t y) :=
  (continuous_yosidaExp A n).clm_apply continuous_const

private lemma hasDerivAt_yosidaExp_apply (A : X →ₗ.[𝕜] X) (n : ℕ) (t : ℝ) (x : X) :
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    HasDerivAt (fun u : ℝ ↦ yosidaExp A n u x)
      (yosidaExp A n t (A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1)) x)) t := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  have hx := ((clmRestrictR (𝕜 := 𝕜) (X := X)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_yosidaExp A n t)).clm_apply (hasDerivAt_const t x)
  rwa [show ((⇑(clmRestrictR (𝕜 := 𝕜) (X := X)) ∘ fun u ↦ yosidaExp A n u) t) 0 = 0 from
    (yosidaExp A n t).map_zero, add_zero] at hx

private lemma seminorm_yosidaExp_sub_le {A : X →ₗ.[𝕜] X} {Γ : Set (Seminorm 𝕜 X)}
    (hA : A.IsSeminormDissipative Γ) (hres : ∀ lam : ℝ, 0 < lam → algebraMap ℝ 𝕜 lam ∈
      A.continuousResolventSet) (hp_norm : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) (m n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {p : Seminorm 𝕜 X} (hp : p ∈ Γ) (x : X) :
    p (yosidaExp A m t x - yosidaExp A n t x) ≤
      t * p (A.yosidaApproximation (algebraMap ℝ 𝕜 ((m : ℝ) + 1)) x -
        A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1)) x) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 (X →L[𝕜] X)
  let Am := A.yosidaApproximation (algebraMap ℝ 𝕜 ((m : ℝ) + 1))
  let An := A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1)); let w : X := Am x - An x
  have hg_cont : Continuous (fun s ↦ yosidaExp A m (t - s) (yosidaExp A n s w)) :=
    ((continuous_yosidaExp A m).comp (continuous_const.sub continuous_id)).clm_apply
      (continuous_yosidaExp_apply A n w)
  have hduhamel : yosidaExp A m t x - yosidaExp A n t x =
      ∫ s in (0 : ℝ)..t, yosidaExp A m (t - s) (yosidaExp A n s w) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s ↦ yosidaExp A m (t - s) (yosidaExp A n s x))
          (-(yosidaExp A m (t - s) (yosidaExp A n s w))) s := fun s _ ↦ by
      have hAm := ((hasDerivAt_yosidaExp A m (t - s)).scomp s
        ((hasDerivAt_id s).const_sub t)).congr_deriv (neg_one_smul _ _)
      refine (((clmRestrictR (𝕜 := 𝕜) (X := X)).hasFDerivAt.comp_hasDerivAt s hAm).clm_apply
        (hasDerivAt_yosidaExp_apply A n s x)).congr_deriv ?_
      have hcomm : yosidaExp A n s * Am = Am * yosidaExp A n s :=
        ((LinearPMap.yosidaApproximation_comm (hres _ (by positivity))
          (hres _ (by positivity))).symm.smul_left (algebraMap ℝ 𝕜 s)).exp_left
      have hswap : Am (yosidaExp A n s x) = yosidaExp A n s (Am x) := by
        change (Am * yosidaExp A n s) x = (yosidaExp A n s * Am) x; rw [hcomm]
      change (-(yosidaExp A m (t - s) * Am)) (yosidaExp A n s x) +
          yosidaExp A m (t - s) (yosidaExp A n s (An x)) = _
      rw [neg_apply, show (yosidaExp A m (t - s) * Am) (yosidaExp A n s x) =
          yosidaExp A m (t - s) (Am (yosidaExp A n s x)) from rfl, hswap,
        (yosidaExp A n s).map_sub, (yosidaExp A m (t - s)).map_sub]; abel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.neg.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg] at hftc
    simp only [sub_zero, sub_self, yosidaExp_zero, one_apply_eq_self] at hftc
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hftc.symm).trans (neg_neg _))
  have hp_cont : Continuous p := continuous_seminorm_of_le_const_real (p.restrictScalars ℝ)
    fun y ↦ (hp_norm p hp y).trans_eq (one_mul _).symm
  have hmono : ∫ s in (0 : ℝ)..t, p (yosidaExp A m (t - s) (yosidaExp A n s w)) ≤
      ∫ _s in (0 : ℝ)..t, p w := intervalIntegral.integral_mono_on ht
    ((hp_cont.comp hg_cont).intervalIntegrable 0 t) intervalIntegrable_const fun s hs ↦
      (seminorm_yosidaExp_le hA hres hp_norm m (sub_nonneg.mpr hs.2) hp _).trans
        (seminorm_yosidaExp_le hA hres hp_norm n hs.1 hp w)
  rw [hduhamel]; exact (real_seminorm_intervalIntegral_le (C := 1) ht hg_cont
    (p.restrictScalars ℝ) fun y ↦ by simpa using hp_norm p hp y).trans
    (hmono.trans_eq (by simp [w, Am, An]))

private lemma tendsto_yosida_seminorm_of_biDense {S : SaksSpace 𝕜 X} {Γ : Set (Seminorm 𝕜 X)}
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ)
    (hres : ∀ lam : ℝ, 0 < lam → algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet)
    {p : Seminorm 𝕜 X} (hp : p ∈ Γ) (hp_seq : ∀ {u : ℕ → X} {z : X},
      Tendsto u atTop (@nhds X S.mixedTopology z) → Tendsto (fun n ↦ p (u n - z)) atTop (𝓝 0))
    (x : A.domain) : Tendsto (fun n : ℕ ↦
      p (A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1)) (x : X) - A x)) atTop (𝓝 0) := by
  have hsmul (y : X) : Tendsto (fun n : ℕ ↦ p (algebraMap ℝ 𝕜 ((n : ℝ) + 1) •
      A.resolvent (algebraMap ℝ 𝕜 ((n : ℝ) + 1)) y - y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨u, hbdd, hu_coarse⟩ := (SaksSpace.isBiDenseDomain_iff S A).mp hD y
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp (hp_seq
      (S.tendsto_mixedTopology_iff.mpr ⟨hbdd, hu_coarse⟩))).2 (ε / 3) (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).mul_const (p (A (u k))) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * p (A (u k))) atTop (𝓝 0))).2 (ε / 3) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg p _)]
    let lam : ℝ := (n : ℝ) + 1; have hlam : 0 < lam := by positivity
    let μ : 𝕜 := algebraMap ℝ 𝕜 lam; let R : X →L[𝕜] X := A.resolvent μ; let uk : X := u k
    have hR_uk : μ • R uk - uk = R (A (u k)) := by
      have h_id := A.resolvent_smul_sub_apply (hres lam hlam) (u k)
      rw [R.map_sub, R.map_smul] at h_id; dsimp only [uk, μ]; nth_rw 2 [← h_id]; abel
    have h1 : p (μ • R (y - uk)) ≤ p (uk - y) := by
      rw [map_smul_eq_mul, norm_algebraMap', Real.norm_of_nonneg hlam.le]
      exact (mul_le_mul_of_nonneg_left (hA.resolvent_seminorm_le hlam (hres lam hlam) hp _)
        hlam.le).trans_eq (by rw [mul_inv_cancel_left₀ hlam.ne', map_sub_rev])
    have h2 := hA.resolvent_seminorm_le hlam (hres lam hlam) hp (A (u k))
    rw [show μ • R y - y = μ • R (y - uk) + (μ • R uk - uk) + (uk - y) by
      rw [R.map_sub, smul_sub]; abel, hR_uk]
    linarith [hk k le_rfl, hN n hn, (map_add_le_add p (μ • R (y - uk) + R (A (u k)))
      (uk - y)).trans (add_le_add (map_add_le_add p _ _) le_rfl)]
  exact (hsmul (A x)).congr fun n ↦ congrArg p (congrArg (· - A x)
    (LinearPMap.yosidaApproximation_apply_eq_smul_resolvent_apply
      (hres _ (by positivity)) x).symm)

/-- **Yosida construction of contraction bi-continuous semigroups**: if `υ` satisfies
`υ ≤ S.coarseTopology` and receives `S.mixedTopology`-convergent sequences, `Γ` is a norming
seminorm system for `υ`, and `A` is bi-densely defined, `Γ`-dissipative, and satisfies the range
condition `(λ₀ • I - A)` surjective for some `λ₀ > 0`, then `A` generates a contraction
bi-continuous semigroup `T` satisfying `p (T(t) x) ≤ p x` for all `t ≥ 0`, `p ∈ Γ`, `x ∈ X`. -/
theorem BiContinuousSemigroup.yosida_contraction_of_biDense_dissipative
    {S : SaksSpace 𝕜 X} [IsSeqComplete S.Mixed] {υ : TopologicalSpace X}
    (h_υ_coarse : υ ≤ S.coarseTopology)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X S.mixedTopology x) → Tendsto u atTop (@nhds X υ x))
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ)
    (hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) :
    ∃ T : BiContinuousSemigroup S, T.IsContraction ∧ T.generator = A ∧
      ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : X, p (T t x) ≤ p x := by
  let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
  let _ : IsTopologicalAddGroup S.Mixed := S.isHausdorffLCS_mixed.toIsTopologicalAddGroup
  let _ : ContinuousSMul 𝕜 S.Mixed := S.isHausdorffLCS_mixed.toContinuousSMul
  let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
  let _ : T2Space S.Mixed := S.isHausdorffLCS_mixed.toT2Space
  let _ : T2Space S.Coarse := S.isHausdorffLCS_coarse.toT2Space
  let ec := toWithLinTop 𝕜 S.coarseTopology; let em := toWithLinTop 𝕜 S.mixedTopology
  have hAnorm := hA.isNormDissipative_of_isNormingSeminormSystem hΓ
  obtain ⟨lam₀, hlam₀, hsurj₀⟩ := hsurj
  have hres (lam : ℝ) (hlam : 0 < lam) : algebraMap ℝ 𝕜 lam ∈ A.continuousResolventSet :=
    hAnorm.mem_resolventSet_of_exists_surjective hlam₀ hsurj₀ hlam
  have hres_norm (lam : ℝ) (hlam : 0 < lam) : ‖A.resolvent (algebraMap ℝ 𝕜 lam)‖ ≤ lam⁻¹ :=
    hAnorm.resolvent_norm_le hlam (hres lam hlam)
  have hq_bound (q : Seminorm 𝕜 X) (hq : @Continuous X ℝ S.coarseTopology _ q) :
      ∃ p ∈ Γ, ∃ C : ℝ≥0, q ≤ C • p := hΓ.isSeminormSystem.continuous_seminorm_iff.mp <|
    @Continuous.comp (WithLinTop υ) S.Coarse ℝ υ S.coarseTopology _ _ _
      (show Continuous (q.comp ec.symm.toLinearMap) from hq)
      ((@continuous_id_iff_le X υ S.coarseTopology).mpr h_υ_coarse)
  have hq_lt {q p : Seminorm 𝕜 X} {C : ℝ≥0} (hq_le : q ≤ C • p) {v : X} {ε : ℝ}
      (hv : p v < ε / ((C : ℝ) + 1)) : q v < ε :=
    ((hq_le v).trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (apply_nonneg p v))).trans_lt
      ((mul_lt_mul_of_pos_left hv (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
  have hyo_bd (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : X) : ‖yosidaExp A k t y‖ ≤ ‖y‖ :=
    ((yosidaExp A k t).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg y) (norm_yosidaExp_le hres_norm k ht))
  have hp_norm : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  have hp_seq {p : Seminorm 𝕜 X} (hp : p ∈ Γ) {u : ℕ → X} {z : X}
      (hu : Tendsto u atTop (@nhds X S.mixedTopology z)) :
      Tendsto (fun n ↦ p (u n - z)) atTop (𝓝 0) := by
    let _ : IsTopologicalAddGroup (WithLinTop υ) := hΓ.isHausdorffLCS.toIsTopologicalAddGroup
    let eυ := toWithLinTop 𝕜 υ
    have hsub : Tendsto (fun n ↦ eυ (u n - z)) atTop (𝓝 0) := by
      simpa [map_sub, sub_self] using
        (show Tendsto (fun n ↦ eυ (u n)) atTop (𝓝 (eυ z)) from h_seq _ _ hu).sub_const (eυ z)
    have hres := ((show Continuous (fun w : WithLinTop υ ↦ p (eυ.symm w)) from
      hΓ.isSeminormSystem.continuous_of_mem hp).tendsto 0).comp hsub
    rw [show p (eυ.symm 0) = 0 by simp] at hres
    exact hres.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [toWithLinTop_symm_apply]
  have hcoarse_of_sem {f : ℕ → X} (hf : ∀ p ∈ Γ, Tendsto (fun n ↦ p (f n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ ec (f n)) atTop (𝓝 0) := by
    refine (PolynormableSpace.withSeminorms 𝕜 S.Coarse).tendsto_nhds _ 0 |>.mpr fun q ε hε ↦ ?_
    obtain ⟨p, hpΓ, C, hq_le⟩ := hq_bound (q.val.comp ec.toLinearMap) q.property
    filter_upwards [(tendsto_order.mp (hf p hpΓ)).2 (ε / ((C : ℝ) + 1)) (by positivity)] with n hn
    rw [sub_zero]; exact hq_lt hq_le hn
  let Y (n : ℕ) := A.yosidaApproximation (algebraMap ℝ 𝕜 ((n : ℝ) + 1))
  have h_unif_cauchy (T₀ : ℝ≥0) (y : X) (q : Seminorm 𝕜 X) (hq_c : @Continuous X ℝ
      S.coarseTopology _ q) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ t ∈ Icc (0 : ℝ) (T₀ : ℝ), q (yosidaExp A m t y - yosidaExp A n t y) < ε := by
    obtain ⟨p, hpΓ, C, hq_le⟩ := hq_bound q hq_c
    let K : ℝ := (C : ℝ) + 1; let T₁ : ℝ := (T₀ : ℝ) + 1
    have hK : 0 < K := (by positivity); have hT₁ : 0 < T₁ := by positivity
    obtain ⟨u, hbdd, hu_c⟩ := (SaksSpace.isBiDenseDomain_iff S A).mp hD y
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp (hp_seq hpΓ
      (S.tendsto_mixedTopology_iff.mpr ⟨hbdd, hu_c⟩))).2 (ε / (3 * K)) (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_yosida_seminorm_of_biDense
      hD hA hres hpΓ (hp_seq hpΓ) (u k))).2 (ε / (6 * K * T₁)) (by positivity))
    refine ⟨N, fun m hm n hn t ht ↦ hq_lt hq_le ?_⟩; let uk : X := u k
    have hAmAn : p (Y m uk - Y n uk) < ε / (3 * K * T₁) := by
      have htri := map_sub_le_add p (Y m uk - A (u k)) (Y n uk - A (u k))
      rw [sub_sub_sub_cancel_right] at htri
      exact htri.trans_lt ((add_lt_add (hN m hm) (hN n hn)).trans_eq (by field_simp; ring))
    have h2' : p (yosidaExp A m t uk - yosidaExp A n t uk) < ε / (3 * K) :=
      (seminorm_yosidaExp_sub_le hA hres hp_norm m n ht.1 hpΓ uk).trans_lt
        ((mul_le_mul ht.2 hAmAn.le (apply_nonneg p _) T₀.val_nonneg).trans_lt
          ((mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)).trans_eq
            (by rw [← div_div, mul_div_cancel₀ _ hT₁.ne'])))
    rw [show yosidaExp A m t y - yosidaExp A n t y = yosidaExp A m t (y - uk) +
      (yosidaExp A m t uk - yosidaExp A n t uk) + yosidaExp A n t (uk - y) by
        rw [(yosidaExp A m t).map_sub, (yosidaExp A n t).map_sub]; abel]
    linarith [hk k le_rfl, (seminorm_yosidaExp_le hA hres hp_norm m ht.1 hpΓ (y - uk)).trans_eq
      (map_sub_rev p _ _), seminorm_yosidaExp_le hA hres hp_norm n ht.1 hpΓ (uk - y),
      (map_add_le_add p (yosidaExp A m t (y - uk) + (yosidaExp A m t uk - yosidaExp A n t uk))
        (yosidaExp A n t (uk - y))).trans (add_le_add (map_add_le_add p _ _) le_rfl),
      show ε / (3 * K) + ε / (3 * K) + ε / (3 * K) = ε / K by field_simp; ring]
  have h_cauchy_mixed (t : ℝ≥0) (y : X) : CauchySeq (fun n ↦ em (yosidaExp A n (t : ℝ) y)) := by
    have hws := (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms
    rw [CauchySeq, cauchy_map_iff, uniformity_eq_comap_nhds_zero S.Mixed, tendsto_comap_iff]
    refine ⟨inferInstance, (hws.tendsto_nhds _ 0).mpr fun q ε hε ↦ ?_⟩
    let R : ℝ := ‖y‖ + 1; have hR : 0 < R := by positivity
    obtain ⟨p, hp_c, hp_le⟩ := (mem_mixedSeminorms_iff.mp q.property) (ε / (4 * R)) (by positivity)
    obtain ⟨N, hN⟩ := h_unif_cauchy t y p hp_c (half_pos hε)
    refine mem_prod_iff.mpr ⟨Ici N, eventually_ge_atTop N, Ici N, eventually_ge_atTop N,
      fun ⟨m, n⟩ ⟨hm, hn⟩ ↦ ?_⟩
    have hnorm_diff : ‖yosidaExp A n (t : ℝ) y - yosidaExp A m (t : ℝ) y‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans
        ((add_le_add (hyo_bd n t.val_nonneg y) (hyo_bd m t.val_nonneg y)).trans
          (by dsimp only [R]; linarith))
    have h_bd2 : ε / (4 * R) * ‖yosidaExp A n (t : ℝ) y - yosidaExp A m (t : ℝ) y‖ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hnorm_diff (by positivity)).trans_eq (by field_simp; ring)
    change q.val (em.symm (em (yosidaExp A n (t : ℝ) y) - em (yosidaExp A m (t : ℝ) y) - 0)) < ε
    rw [sub_zero, ← map_sub, toWithLinTop_symm_apply]
    linarith [hp_le (yosidaExp A n (t : ℝ) y - yosidaExp A m (t : ℝ) y),
      hN n hn m hm (t : ℝ) ⟨t.val_nonneg, le_rfl⟩, h_bd2]
  let Tfun : ℝ≥0 → X → X :=
    fun t y ↦ em.symm (limUnder atTop fun n ↦ em (yosidaExp A n (t : ℝ) y))
  have hT_lim_mix (t : ℝ≥0) (y : X) :
      Tendsto (fun n ↦ em (yosidaExp A n (t : ℝ) y)) atTop (𝓝 (em (Tfun t y))) := by
    obtain ⟨z, hz⟩ := IsSeqComplete.cauchySeq_tendsto _ (h_cauchy_mixed t y)
    dsimp only [Tfun]; rwa [toWithLinTop_apply_symm, hz.limUnder_eq]
  have hT_lim_coarse (t : ℝ≥0) (y : X) :
      Tendsto (fun n ↦ ec (yosidaExp A n (t : ℝ) y)) atTop (𝓝 (ec (Tfun t y))) :=
    (hT_lim_mix t y).mono_right (nhds_mono S.mixed_le_coarse)
  have hT_norm_le (t : ℝ≥0) (y : X) : ‖Tfun t y‖ ≤ ‖y‖ := by
    let _ : TopologicalSpace X := S.coarseTopology
    have hT_c : Tendsto (fun n ↦ yosidaExp A n (t : ℝ) y) atTop
        (@nhds X S.coarseTopology (Tfun t y)) := hT_lim_coarse t y
    simpa [Metric.mem_closedBall, dist_zero_right] using (S.isClosed_closedBall_coarse ‖y‖
      ).mem_of_tendsto hT_c (Eventually.of_forall fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hyo_bd n t.val_nonneg y)
  have hT_sem_le (t : ℝ≥0) {p : Seminorm 𝕜 X} (hp : p ∈ Γ) (x : X) : p (Tfun t x) ≤ p x :=
    le_of_tendsto (((show Continuous (fun z : WithLinTop υ ↦ p ((toWithLinTop 𝕜 υ).symm z)) from
      hΓ.isSeminormSystem.continuous_of_mem hp).tendsto _).comp (h_seq _ _ (hT_lim_mix t x)))
      (Eventually.of_forall fun n ↦ seminorm_yosidaExp_le hA hres hp_norm n t.val_nonneg hp x)
  have hT_unif_coarse (T₀ : ℝ≥0) (y : X) :
      TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ ec (yosidaExp A n (t : ℝ) y))
        (fun t ↦ ec (Tfun t y)) atTop (Icc 0 T₀) := by
    rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Coarse, tendsto_comap_iff]
    refine ((PolynormableSpace.withSeminorms 𝕜 S.Coarse).tendsto_nhds _ 0).mpr fun q ε hε ↦ ?_
    obtain ⟨N, hN⟩ := h_unif_cauchy T₀ y (q.val.comp ec.toLinearMap) q.property (half_pos hε)
    refine mem_prod_iff.mpr ⟨Ici N, eventually_ge_atTop N, Icc 0 T₀, mem_principal_self _,
      fun ⟨n, t⟩ ⟨hn, ht⟩ ↦ ?_⟩
    have hlim_mn : Tendsto (fun m ↦ q.val (ec (yosidaExp A m (t : ℝ) y - yosidaExp A n (t : ℝ) y)))
        atTop (𝓝 (q.val (ec (Tfun t y) - ec (yosidaExp A n (t : ℝ) y)))) :=
      ((q.property.tendsto _).comp ((hT_lim_coarse t y).sub_const _)).congr fun m ↦ by
        rw [map_sub]; rfl
    change q.val (ec (yosidaExp A n (t : ℝ) y) - ec (Tfun t y) - 0) < ε; rw [sub_zero, map_sub_rev]
    exact (le_of_tendsto hlim_mn (eventually_atTop.mpr ⟨N, fun m hm ↦
      (hN m hm n hn (t : ℝ) ⟨t.val_nonneg, ht.2⟩).le⟩)).trans_lt (half_lt_self hε)
  have hT_add (t : ℝ≥0) (x y : X) : Tfun t (x + y) = Tfun t x + Tfun t y :=
    congrArg em.symm (tendsto_nhds_unique (hT_lim_mix t (x + y))
      (show Tendsto _ atTop (𝓝 (em (Tfun t x + Tfun t y))) from by
        rw [em.map_add]; exact ((hT_lim_mix t x).add (hT_lim_mix t y)).congr fun n ↦
          (em.map_add ..).symm.trans (congrArg em ((yosidaExp A n (t : ℝ)).map_add x y).symm)))
  have hT_smul (t : ℝ≥0) (c : 𝕜) (x : X) : Tfun t (c • x) = c • Tfun t x :=
    congrArg em.symm (tendsto_nhds_unique (hT_lim_mix t (c • x))
      (show Tendsto _ atTop (𝓝 (em (c • Tfun t x))) from by
        rw [em.map_smul]; exact ((hT_lim_mix t x).const_smul c).congr fun n ↦
          (em.map_smul ..).symm.trans (congrArg em ((yosidaExp A n (t : ℝ)).map_smul c x).symm)))
  let Top (t : ℝ≥0) : X →L[𝕜] X := LinearMap.mkContinuous
    ({ toFun := Tfun t, map_add' := hT_add t, map_smul' := hT_smul t } : X →ₗ[𝕜] X) 1
    fun y ↦ (hT_norm_le t y).trans_eq (one_mul _).symm
  have hT_zero : Top 0 = ContinuousLinearMap.id 𝕜 X := by
    ext y; exact (congrArg em.symm (tendsto_nhds_unique (tendsto_const_nhds (x := em y))
      ((hT_lim_mix 0 y).congr fun n ↦ by simp [yosidaExp_zero]))).symm
  have hT_add_time (t s : ℝ≥0) : Top (t + s) = (Top t).comp (Top s) := by
    ext y; have h1 : Tendsto (fun n ↦ em (yosidaExp A n (t : ℝ) (yosidaExp A n (s : ℝ) y))) atTop
        (𝓝 (em (Tfun (t + s) y))) :=
      (hT_lim_mix (t + s) y).congr fun n ↦ by rw [NNReal.coe_add, yosidaExp_add]; rfl
    have h_first : Tendsto (fun n ↦ em (yosidaExp A n (t : ℝ) (yosidaExp A n (s : ℝ) y -
        Tfun s y))) atTop (𝓝 0) :=
      S.tendsto_mixedTopology_iff.mpr ⟨isBounded_iff_forall_norm_le.mpr ⟨2 * ‖y‖, by
        rintro _ ⟨n, rfl⟩; exact (hyo_bd n t.val_nonneg _).trans ((norm_sub_le _ _).trans
          ((add_le_add (hyo_bd n s.val_nonneg y) (hT_norm_le s y)).trans_eq (two_mul _).symm))⟩,
        hcoarse_of_sem fun p hpΓ ↦ squeeze_zero (fun _ ↦ apply_nonneg p _)
          (fun n ↦ seminorm_yosidaExp_le hA hres hp_norm n t.val_nonneg hpΓ _)
          (hp_seq hpΓ (hT_lim_mix s y))⟩
    have hsum := h_first.add (hT_lim_mix t (Tfun s y)); rw [zero_add] at hsum
    exact congrArg em.symm (tendsto_nhds_unique h1 (hsum.congr fun n ↦ by
      rw [← em.map_add, (yosidaExp A n (t : ℝ)).map_sub, sub_add_cancel]))
  let T : BiContinuousSemigroup S :=
    { toFun := Top, map_zero' := hT_zero, map_add' := hT_add_time
      coarse_strongly_continuous' := fun x ↦ continuous_iff_continuousAt.mpr fun t₀ ↦
        ((hT_unif_coarse (t₀ + 1) x).continuousOn (Eventually.frequently (Eventually.of_forall
          fun n ↦ (S.toCoarseCLM.continuous.comp ((continuous_yosidaExp_apply A n x).comp
            NNReal.continuous_coe)).continuousOn.congr fun s _ ↦ (S.toCoarseCLM_apply _).symm)
          )).continuousAt (Filter.mem_of_superset (NNReal.continuous_coe.continuousAt
            (Iio_mem_nhds (lt_add_one (t₀ : ℝ)))) fun s (hs : (s : ℝ) < (t₀ : ℝ) + 1) ↦
              ⟨zero_le, NNReal.coe_le_coe.mp hs.le⟩)
      exp_bounded' := ⟨1, 0, le_rfl, fun t ↦ by
        simpa using ContinuousLinearMap.opNorm_le_bound (Top t) zero_le_one fun y ↦
          (hT_norm_le t y).trans_eq (one_mul _).symm⟩
      locally_bi_equicontinuous' := fun T₀ u x hbdd hu ↦ by
        rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Coarse,
          tendsto_comap_iff]
        refine ((PolynormableSpace.withSeminorms 𝕜 S.Coarse).tendsto_nhds _ 0).mpr fun q ε hε ↦ ?_
        obtain ⟨p, hpΓ, C, hq_le⟩ := hq_bound (q.val.comp ec.toLinearMap) q.property
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (hp_seq hpΓ
          (S.tendsto_mixedTopology_iff.mpr ⟨hbdd, hu⟩))).2 (ε / ((C : ℝ) + 1)) (by positivity))
        refine mem_prod_iff.mpr ⟨Ici N, eventually_ge_atTop N, Icc 0 T₀, mem_principal_self _,
          fun ⟨n, t⟩ ⟨hn, _⟩ ↦ ?_⟩
        change q.val (ec (Tfun t (u n - x)) - 0 - 0) < ε; rw [sub_zero, sub_zero]
        exact hq_lt hq_le ((hT_sem_le t hpΓ _).trans_lt (hN n hn)) }
  have hT_contr : T.IsContraction := (isContraction_iff T).mpr fun t ↦
    LinearMap.mkContinuous_norm_le _ zero_le_one fun y ↦ by simpa using hT_norm_le t y
  have h_le : A ≤ T.generator := by
    have h_int_id (x : A.domain) {t : ℝ} (ht : 0 ≤ t) : T t.toNNReal (x : X) - (x : X) =
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal (A x)) 0 t := by
      let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
      refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
      rw [S.strongDual_coarse_seqIntervalIntegral ht (T.continuousOn_orbit_coarse (A x))
        (T.isBounded_orbit_image (A x) ht) φ]
      let φK : StrongDual 𝕜 X := φ.comp S.toCoarseCLM; let φR : X →L[ℝ] 𝕜 := φK.restrictScalars ℝ
      have h_id_n (n : ℕ) : φ (ec (yosidaExp A n t (x : X) - (x : X))) =
          ∫ s in (0 : ℝ)..t, φ (ec (yosidaExp A n s (Y n (x : X)))) := by
        have hi := (continuous_yosidaExp_apply A n (Y n (x : X))).intervalIntegrable
          (μ := volume) 0 t
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hasDerivAt_yosidaExp_apply A n s (x : X)) hi
        rw [yosidaExp_zero, one_apply_eq_self] at hint
        dsimp only [ec]; simp_rw [← S.toCoarseCLM_apply]; change φR _ = ∫ s in (0 : ℝ)..t, φR _
        rw [← hint, ← φR.intervalIntegral_comp_comm hi]
      have hT_c_s {s : ℝ} (hs : 0 ≤ s) (y : X) :
          Tendsto (fun n ↦ ec (yosidaExp A n s y)) atTop (𝓝 (ec (T s.toNNReal y))) := by
        change Tendsto _ _ (𝓝 (ec (Tfun s.toNNReal y)))
        simpa [Real.coe_toNNReal s hs] using hT_lim_coarse s.toNNReal y
      have hlhs : Tendsto (fun n ↦ φ (ec (yosidaExp A n t (x : X) - (x : X)))) atTop
          (𝓝 (φ (ec (T t.toNNReal (x : X) - (x : X))))) := (φ.continuous.tendsto _).comp
        (((hT_c_s ht (x : X)).sub_const (ec (x : X))).congr fun _ ↦ (ec.map_sub _ _).symm)
      have hrhs : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, φ (ec (yosidaExp A n s (Y n (x : X)))))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, φ (ec (T s.toNNReal (A x))))) := by
        dsimp only [ec]; simp_rw [intervalIntegral.integral_of_le ht, ← S.toCoarseCLM_apply]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φK‖ * ‖A x‖)
          (fun n ↦ (φR.continuous.comp (continuous_yosidaExp_apply A n _)).aestronglyMeasurable)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
        · have hAn_norm : ‖Y n (x : X)‖ ≤ ‖A x‖ := by
            dsimp only [Y]; rw [LinearPMap.yosidaApproximation_apply_eq_smul_resolvent_apply
              (hres _ (by positivity)) x, norm_smul, norm_algebraMap',
              Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left (((A.resolvent _).le_opNorm (A x)).trans
              (mul_le_mul_of_nonneg_right (hres_norm _ (by positivity)) (norm_nonneg _)))
              (by positivity)).trans_eq (mul_inv_cancel_left₀ (by positivity) _)
          exact (φK.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((hyo_bd n hs.1.le _).trans hAn_norm) (norm_nonneg φK))
        · have h_p1 := hcoarse_of_sem fun p hpΓ ↦ squeeze_zero (fun _ ↦ apply_nonneg p _)
            (fun n ↦ seminorm_yosidaExp_le hA hres hp_norm n hs.1.le hpΓ _)
            (tendsto_yosida_seminorm_of_biDense hD hA hres hpΓ (hp_seq hpΓ) x)
          have h_sum := (h_p1.add (hT_c_s hs.1.le (A x))).congr fun n ↦ by
            rw [← ec.map_add, (yosidaExp A n s).map_sub, sub_add_cancel]
          rw [zero_add] at h_sum; dsimp only [ec] at h_sum; simp_rw [S.toCoarseCLM_apply]
          exact (φ.continuous.tendsto _).comp h_sum
      exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (h_id_n n).symm)
    have hmem_gen (x : A.domain) : ∃ h : (x : X) ∈ T.generator.domain,
        T.generator ⟨(x : X), h⟩ = A x := by
      have hlim : Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x : X) - (x : X)))
          (𝓝[>] 0) (@nhds X S.coarseTopology (A x)) := by
        have havg := tendsto_inv_smul_seqIntervalIntegral_coarse S (((T.continuous_coarse_orbit
          (A x)).comp continuous_real_toNNReal).continuousOn)
          (fun _ _ ↦ T.isBounded_orbit_image (A x) (by positivity))
        rw [show T (0 : ℝ).toNNReal (A x) = A x by simp [Real.toNNReal_zero]] at havg
        exact havg.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
          congrArg (algebraMap ℝ 𝕜 t⁻¹ • ·) (h_int_id x ht.le).symm)
      have hbdd : Bornology.IsBounded ((fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ •
          (T t.toNNReal (x : X) - (x : X))) '' Ioc 0 1) := by
        refine isBounded_iff_forall_norm_le.mpr ⟨‖A x‖, fun _ ⟨t, ht, ht'⟩ ↦ ?_⟩
        rw [← ht']; dsimp only; rw [h_int_id x ht.1.le, norm_smul, norm_algebraMap',
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
        have hbound := S.norm_seqIntervalIntegral_le ht.1.le (T.continuousOn_orbit_coarse (A x))
          fun s _ ↦ hT_norm_le s.toNNReal (A x)
        rw [sub_zero] at hbound; exact (mul_le_mul_of_nonneg_left hbound
          (inv_pos.mpr ht.1).le).trans_eq (inv_mul_cancel_left₀ ht.1.ne' _)
      exact ⟨(T.mem_generator_domain_iff _).mpr ⟨⟨A x, hlim⟩, hbdd⟩,
        (T.generator_eq_iff ⟨(x : X), _⟩ (A x)).mpr hlim⟩
    exact ⟨fun x hx ↦ (hmem_gen ⟨x, hx⟩).1, fun x y hxy ↦ by
      rw [← (hmem_gen x).2]; exact congrArg T.generator (Subtype.ext hxy)⟩
  have hgen_eq : A = T.generator := LinearPMap.eq_of_le_of_mem_continuousResolventSet h_le
    (hres 1 zero_lt_one) (T.mem_resolventSet_generator hT_contr.hasType_zero zero_lt_one)
  exact ⟨T, hT_contr, hgen_eq.symm, fun t _ hp x ↦ hT_sem_le t hp x⟩

/-- **Bi-continuous Lumer--Phillips theorem** (range characterization for `Γ`-dissipative
bi-densely defined operators): for `υ ≤ S.coarseTopology` receiving `S.mixedTopology`-convergent
sequences and a norming seminorm system `Γ` for `υ`, a bi-densely defined `Γ`-dissipative operator
`A` generates a contraction bi-continuous semigroup iff `λ • I - A` is surjective for some
`λ > 0`. -/
theorem BiContinuousSemigroup.biContinuous_contraction_iff_surjective
    {S : SaksSpace 𝕜 X} [IsSeqComplete S.Mixed] {υ : TopologicalSpace X}
    (h_υ_coarse : υ ≤ S.coarseTopology)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X S.mixedTopology x) → Tendsto u atTop (@nhds X υ x))
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ) :
    (∃ T : BiContinuousSemigroup S, T.IsContraction ∧ T.generator = A) ↔
      ∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) := by
  let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
  refine ⟨fun ⟨T, hT, hgen⟩ ↦ ⟨1, zero_lt_one, (LinearPMap.isResolventAt_resolvent (hgen ▸
      T.mem_resolventSet_generator hT.hasType_zero zero_lt_one)).smul_sub_surjective⟩,
    fun hsurj ↦ ?_⟩
  obtain ⟨T, hT, hgen, _⟩ := BiContinuousSemigroup.yosida_contraction_of_biDense_dissipative
    h_υ_coarse h_seq hΓ hD hA hsurj; exact ⟨T, hT, hgen⟩

/-- **Bi-continuous Lumer--Phillips seminorm-contraction equivalence**: a bi-densely defined
operator `A` generates a contraction bi-continuous semigroup contracting a norming seminorm system
`Γ` for `υ` iff `λ • I - A` is surjective for some `λ > 0` and `A` is `Γ`-dissipative for some
norming seminorm system `Γ` for `υ`. -/
theorem BiContinuousSemigroup.biContinuous_contraction_seminorms_iff
    {S : SaksSpace 𝕜 X} [IsSeqComplete S.Mixed] {υ : TopologicalSpace X}
    (h_υ_coarse : υ ≤ S.coarseTopology)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X S.mixedTopology x) → Tendsto u atTop (@nhds X υ x))
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) :
    (∃ (T : BiContinuousSemigroup S) (Γ : Set (Seminorm 𝕜 X)),
        T.IsContraction ∧ T.generator = A ∧ IsNormingSeminormSystem 𝕜 υ Γ ∧
          ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : X, p (T t x) ≤ p x) ↔
      (∃ lam : ℝ, 0 < lam ∧
          Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ∧
        ∃ Γ : Set (Seminorm 𝕜 X),
          IsNormingSeminormSystem 𝕜 υ Γ ∧ A.IsSeminormDissipative Γ := by
  let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
  refine ⟨fun ⟨T, Γ, hT, hgen, hΓ, hT_contr⟩ ↦ ?_, fun ⟨hsurj, Γ, hΓ, hA⟩ ↦ ?_⟩
  · subst hgen; exact ⟨⟨1, zero_lt_one, (LinearPMap.isResolventAt_resolvent
        (T.mem_resolventSet_generator hT.hasType_zero zero_lt_one)).smul_sub_surjective⟩,
      Γ, hΓ, T.isSeminormDissipative_generator_of_contractive hT h_seq
        (fun _ hp ↦ hΓ.isSeminormSystem.continuous_of_mem hp) hT_contr⟩
  · obtain ⟨T, hT, hgen, hc⟩ := BiContinuousSemigroup.yosida_contraction_of_biDense_dissipative
      h_υ_coarse h_seq hΓ hD hA hsurj; exact ⟨T, Γ, hT, hgen, hΓ, hc⟩

end YosidaGeneration

end LocallyConvex
