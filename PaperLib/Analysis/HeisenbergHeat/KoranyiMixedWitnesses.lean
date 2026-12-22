module

public import PaperLib.Analysis.HeisenbergHeat.KoranyiMixedLp

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Korányi Surface Measure Regularity and Mixed $L^p_{|x|_h} L^{\bar p}_\theta$ Separation Witnesses

This module establishes regularity properties of the Korányi polar surface measure $\sigma_n$
(`IsOpenPosMeasure`, `NullSingletonClass` for $n \ge 1$, exact atomicity at $n = 0$), radial
non-emptiness witnesses, $n = 0$ angular-exponent equivalence, and $n \ge 1$ strict angular-nesting
separation witnesses for `HeisenbergGroupN.MemKoranyiMixedLp`.

## Main declarations

* `HeisenbergGroupN.instIsOpenPosMeasureKoranyiSurfaceMeasure`
* `HeisenbergGroupN.instNullSingletonClassKoranyiSurfaceMeasure`
* `HeisenbergGroupN.exists_isOpen_koranyiSurfaceMeasure_pos_lt`
* `HeisenbergGroupN.koranyiMixedLpRadialWitness`
* `HeisenbergGroupN.memKoranyiMixedLp_koranyiMixedLpRadialWitness`
* `HeisenbergGroupN.koranyiSurfaceMeasure_zero_singleton`
* `HeisenbergGroupN.memKoranyiMixedLp_zero_iff_memKoranyiMixedLp`
* `HeisenbergGroupN.exists_memKoranyiMixedLp_not_memKoranyiMixedLp`

## References

* Zhongci Hang, Xiang Li, Dunyan Yan, *Mixed radial-angular bounds for Hardy-type operators on
  Heisenberg groups*, arXiv:2304.11792 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace HeisenbergGroupN

section RegularityAndWitnesses

/-- `koranyiSurfaceMeasure n` is strictly positive on nonempty open sets. -/
instance instIsOpenPosMeasureKoranyiSurfaceMeasure (n : ℕ) :
    (koranyiSurfaceMeasure n).IsOpenPosMeasure where
  open_pos U hUo hUne := by
    rw [koranyiSurfaceMeasure_apply hUo.measurableSet]
    refine mul_ne_zero (by simp) ?_
    have hpre_open : IsOpen ((homeomorphKoranyiSphereProd n) ⁻¹'
        (U ×ˢ Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩)) :=
      (hUo.prod isOpen_Iio).preimage (homeomorphKoranyiSphereProd n).continuous
    have hemb : IsOpenEmbedding (Subtype.val :
        ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) → HeisenbergGroupN n) :=
      isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
    have hcone_open : IsOpen {η : HeisenbergGroupN n |
        η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ U} := by
      have hset : Subtype.val '' ((homeomorphKoranyiSphereProd n) ⁻¹'
          (U ×ˢ Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩)) =
          {η : HeisenbergGroupN n | η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ U} := by
        ext η
        constructor
        · rintro ⟨⟨ζ, hζ⟩, hmem, rfl⟩
          simp only [mem_preimage, mem_prod, homeomorphKoranyiSphereProd_apply, mem_Iio,
            ← Subtype.coe_lt_coe] at hmem
          exact ⟨hζ, hmem.2, hmem.1⟩
        · rintro ⟨hη, hlt, hU⟩
          exact ⟨⟨η, hη⟩, by simpa [mem_preimage, mem_prod, homeomorphKoranyiSphereProd_apply,
            mem_Iio, ← Subtype.coe_lt_coe] using ⟨hU, hlt⟩, rfl⟩
      rw [← hset]
      exact hemb.isOpenMap _ hpre_open
    obtain ⟨ω, hω⟩ := hUne
    have hcone_ne : {η : HeisenbergGroupN n |
        η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ U}.Nonempty := by
      refine ⟨dilation (1 / 2 : ℝ) (ω : HeisenbergGroupN n), ?_, ?_, ?_⟩
      · intro h
        have h0 : koranyiNorm (dilation (1 / 2 : ℝ) (ω : HeisenbergGroupN n)) = 0 := by
          rw [h, koranyiNorm_one]
        rw [koranyiNorm_dilation, abs_of_pos (by norm_num), koranyiNorm_coe_sphere] at h0
        norm_num at h0
      · rw [koranyiNorm_dilation, abs_of_pos (by norm_num), koranyiNorm_coe_sphere, mul_one]
        norm_num
      · simpa [koranyiDirection_dilation_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hω
    have hvol_open : (volume : Measure (HeisenbergGroupN n)).IsOpenPosMeasure := by
      rw [volume_def]
      exact homeomorphProd.symm.continuous.isOpenPosMeasure_map homeomorphProd.symm.surjective
    exact hcone_open.measure_ne_zero (volume : Measure (HeisenbergGroupN n)) hcone_ne

/-- For $n \ge 1$, `koranyiSurfaceMeasure n` assigns measure zero to every singleton. -/
instance instNullSingletonClassKoranyiSurfaceMeasure {n : ℕ} [NeZero n] :
    NullSingletonClass (koranyiSurfaceMeasure n) where
  measure_singleton ω := by
    rw [koranyiSurfaceMeasure_apply (measurableSet_singleton ω)]
    let V := EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ)
    let v₁ : V := ((ω : HeisenbergGroupN n).x, ((ω : HeisenbergGroupN n).y, 0))
    let v₂ : V := (0, (0, 1))
    let W : Submodule ℝ V := Submodule.span ℝ ({v₁, v₂} : Set V)
    have hfin_W : Module.finrank ℝ W ≤ 2 := by
      have hcard : ({v₁, v₂} : Set V).toFinset.card ≤ 2 := by
        simpa using Finset.card_insert_le v₁ {v₂}
      have hle : Module.finrank ℝ W ≤ ({v₁, v₂} : Set V).toFinset.card :=
        finrank_span_le_card ({v₁, v₂} : Set V)
      exact hle.trans (Nat.cast_le.mpr hcard)
    have hfin_V : Module.finrank ℝ V = 2 * n + 1 := by
      simp only [V, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; omega
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hfr := congrArg (fun M : Submodule ℝ V ↦ Module.finrank ℝ M) htop
      rw [finrank_top, hfin_V] at hfr; omega
    let μV : Measure V := (volume : Measure (EuclideanSpace ℝ (Fin n))).prod
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ))
    have hμV : μV.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hW_null : (volume : Measure V) (W : Set V) = 0 := by
      have h0 : μV (W : Set V) = 0 := Measure.addHaar_submodule μV W hW_ne_top
      have hvol_eq : (volume : Measure V) = μV := by
        dsimp [μV, V]
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      rwa [hvol_eq]
    have hsub : {η : HeisenbergGroupN n |
          η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ ({ω} : Set _)} ⊆
        measurableEquivProd.symm '' (W : Set V) := by
      rintro η ⟨_, _, hω_mem⟩
      refine ⟨measurableEquivProd η, ?_, measurableEquivProd.symm_apply_apply η⟩
      have heq : η = dilation (koranyiNorm η) (ω : HeisenbergGroupN n) := by
        rw [← Set.mem_singleton_iff.mp hω_mem]
        exact (dilation_koranyiNorm_mul_koranyiDirection η).symm
      have hcoord : measurableEquivProd η =
          koranyiNorm η • v₁ + (koranyiNorm η ^ 2 * (ω : HeisenbergGroupN n).τ) • v₂ := by
        conv_lhs => rw [heq]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i
          change koranyiNorm η * (ω : HeisenbergGroupN n).x i =
            koranyiNorm η * (ω : HeisenbergGroupN n).x i +
              (koranyiNorm η ^ 2 * (ω : HeisenbergGroupN n).τ) * 0
          ring
        · ext i
          change koranyiNorm η * (ω : HeisenbergGroupN n).y i =
            koranyiNorm η * (ω : HeisenbergGroupN n).y i +
              (koranyiNorm η ^ 2 * (ω : HeisenbergGroupN n).τ) * 0
          ring
        · change koranyiNorm η ^ 2 * (ω : HeisenbergGroupN n).τ =
            koranyiNorm η * 0 + (koranyiNorm η ^ 2 * (ω : HeisenbergGroupN n).τ) * 1
          ring
      rw [hcoord]
      exact W.add_mem (W.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (W.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have himg_null : (volume : Measure (HeisenbergGroupN n))
        (measurableEquivProd.symm '' (W : Set V)) = 0 := by
      rw [volume_def, Measure.map_apply measurableEquivProd.symm.measurable
          (measurableEquivProd.symm.measurableEmbedding.measurableSet_image.mpr
            W.isClosed_of_finiteDimensional.measurableSet),
        Set.preimage_image_eq _ measurableEquivProd.symm.injective]
      exact hW_null
    rw [measure_mono_null hsub himg_null, mul_zero]

private lemma tendsto_ball_koranyiSurfaceMeasure_zero {n : ℕ} [NeZero n]
    (ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ koranyiSurfaceMeasure n (Metric.ball ω₀ (min r (1 / (k + 1 : ℝ)))))
      atTop (𝓝 0) := by
  let B : ℕ → Set (Metric.sphere (1 : HeisenbergGroupN n) 1) :=
    fun k ↦ Metric.ball ω₀ (min r (1 / (k + 1 : ℝ)))
  have hB_anti : Antitone B := fun i j hij ↦ Metric.ball_subset_ball <|
    min_le_min le_rfl <| one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hB_inter : (⋂ k : ℕ, B k) = {ω₀} := by
    ext ω
    simp only [Set.mem_iInter, B, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h k ↦ by subst h; rw [dist_self]; exact lt_min hr (by positivity)⟩
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact absurd (lt_of_lt_of_le (h k) (min_le_right _ _)) (not_lt.mpr hk.le)
  have hmeas : ∀ k, NullMeasurableSet (B k) (koranyiSurfaceMeasure n) := fun k ↦
    (isOpen_ball (x := ω₀) (ε := min r (1 / (k + 1 : ℝ)))).measurableSet.nullMeasurableSet
  have h := tendsto_measure_iInter_atTop (μ := koranyiSurfaceMeasure n) hmeas hB_anti
    ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, B, hB_inter, measure_singleton] using h

/-- For $n \ge 1$ and $\delta > 0$, there exists an open $U \subseteq \mathbf{S}_{\mathbf{H}_n}$
with $0 < \sigma_n(U) < \delta$. -/
theorem exists_isOpen_koranyiSurfaceMeasure_pos_lt {n : ℕ} [NeZero n] {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ U : Set (Metric.sphere (1 : HeisenbergGroupN n) 1),
      IsOpen U ∧ 0 < koranyiSurfaceMeasure n U ∧ koranyiSurfaceMeasure n U < δ := by
  let ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1 :=
    ⟨⟨0, 0, 1⟩, mem_sphere_one_iff.mpr (by rw [koranyiNorm_def]; simp)⟩
  have htend := tendsto_ball_koranyiSurfaceMeasure_zero ω₀ 1 zero_lt_one
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  refine ⟨Metric.ball ω₀ (min 1 (1 / (k + 1 : ℝ))), isOpen_ball, ?_, hk⟩
  exact isOpen_ball.measure_pos _ ⟨ω₀, Metric.mem_ball_self (lt_min zero_lt_one (by positivity))⟩

/-- Explicit radial decay profile $\mathbf{1}_{(1, \infty)}(|\eta|_{\mathbf{H}_n})
|\eta|_{\mathbf{H}_n}^{-(2n+2)/p - 1}$ in $L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)$. -/
noncomputable def koranyiMixedLpRadialWitness (n : ℕ) (p : ℝ) (η : HeisenbergGroupN n) : ℝ :=
  if 1 < koranyiNorm η then koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + 1)) else 0

theorem memKoranyiMixedLp_koranyiMixedLpRadialWitness {n : ℕ} {p : ℝ} (hp : 0 < p)
    (pBar : ℝ≥0∞) :
    MemKoranyiMixedLp (koranyiMixedLpRadialWitness n p) (ENNReal.ofReal p) pBar := by
  let φ : ℝ → ℝ := fun r ↦ if 1 < r then r ^ (-((2 * n + 2 : ℝ) / p + 1)) else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.pow_const _) measurable_const
  have hφ_oi : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ φ (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (hφ_meas.comp measurable_subtypeVal).aestronglyMeasurable
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine memKoranyiMixedLp_radial_of_memLp hφ_meas ?_
  rw [memLp_iff_eLpNorm_of_ne_zero hp0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hφ_oi,
    ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le ?_
  rw [TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r : ℝ ↦ ‖φ r‖ₑ ^ p]
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * n + 1)) * ‖φ r‖ₑ ^ p =
        (Set.Ioi (1 : ℝ)).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-1 - p))) r := by
    intro r hr
    by_cases hr1 : 1 < r
    · have hr1_mem : r ∈ Set.Ioi (1 : ℝ) := hr1
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      have hφ_eq : φ r = r ^ (-((2 * n + 2 : ℝ) / p + 1)) :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h)
      rw [Set.indicator_of_mem hr1_mem, hφ_eq, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _),
        ← Real.rpow_mul hr_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
        ← Real.rpow_natCast r (2 * n + 1), ← Real.rpow_add hr_pos]
      congr 2; push_cast; field_simp [hp.ne']; ring
    · have hr1_not : r ∉ Set.Ioi (1 : ℝ) := hr1
      simp [φ, hr1, hr1_not, ENNReal.zero_rpow_of_pos hp]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi zero_le_one),
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith : -1 - p < -1) one_pos]
  exact ENNReal.ofReal_ne_top

private lemma sphere_zero_tau_abs (ω : Metric.sphere (1 : HeisenbergGroupN 0) 1) :
    |((ω : HeisenbergGroupN 0).τ)| = 1 := by
  have hnorm := koranyiNorm_coe_sphere ω
  have hx : (ω : HeisenbergGroupN 0).x = 0 := Subsingleton.elim _ 0
  have hy : (ω : HeisenbergGroupN 0).y = 0 := Subsingleton.elim _ 0
  rw [koranyiNorm_def, hx, hy] at hnorm
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    zero_add, Real.sqrt_sq_eq_abs] at hnorm
  have hsq : Real.sqrt |(ω : HeisenbergGroupN 0).τ| ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hnorm
  simpa [Real.sq_sqrt (abs_nonneg _)] using hsq

/-- Exact atomicity of $\sigma_0$ on $\mathbf{S}_{\mathbf{H}_0}$: every singleton has surface
measure $2$. -/
theorem koranyiSurfaceMeasure_zero_singleton
    (ω : Metric.sphere (1 : HeisenbergGroupN 0) 1) :
    koranyiSurfaceMeasure 0 {ω} = 2 := by
  have hτ_cases : (ω : HeisenbergGroupN 0).τ = 1 ∨ (ω : HeisenbergGroupN 0).τ = -1 :=
    abs_eq zero_le_one |>.mp (sphere_zero_tau_abs ω)
  let sgn : ℝ := (ω : HeisenbergGroupN 0).τ
  let J : Set ℝ := if 0 < sgn then Set.Ioo (0 : ℝ) 1 else Set.Ioo (-1 : ℝ) 0
  have hcone_eq : measurableEquivProd.symm ⁻¹'
      {η : HeisenbergGroupN 0 |
        η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ ({ω} : Set _)} =
      Set.univ ×ˢ (Set.univ ×ˢ J) := by
    ext ⟨x, y, τ⟩
    have hx : x = 0 := Subsingleton.elim x 0
    have hy : y = 0 := Subsingleton.elim y 0
    have hη_norm : koranyiNorm (⟨x, y, τ⟩ : HeisenbergGroupN 0) = Real.sqrt |τ| := by
      rw [koranyiNorm_def, hx, hy]; simp [Real.sqrt_sq_eq_abs]
    simp only [Set.mem_preimage, measurableEquivProd_symm_apply, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, true_and]
    by_cases hτ0 : τ = 0
    · subst hτ0
      have h1 : (⟨x, y, (0 : ℝ)⟩ : HeisenbergGroupN 0) = 1 := by
        ext i <;> [exact Fin.elim0 i; exact Fin.elim0 i; rfl]
      have h0J : (0 : ℝ) ∉ J := by dsimp [J]; split_ifs <;> simp
      simp [h1, h0J]
    · have hne1 : (⟨x, y, τ⟩ : HeisenbergGroupN 0) ≠ 1 :=
        fun h ↦ hτ0 (congrArg HeisenbergGroupN.τ h)
      have hdir_tau : (koranyiDirection (⟨x, y, τ⟩ : HeisenbergGroupN 0) :
          HeisenbergGroupN 0).τ = τ / |τ| := by
        rw [koranyiDirection_of_ne_one hne1, dilation_τ, hη_norm, inv_pow,
          Real.sq_sqrt (abs_nonneg τ), inv_mul_eq_div]
      have hlt_iff : koranyiNorm (⟨x, y, τ⟩ : HeisenbergGroupN 0) < 1 ↔ |τ| < 1 := by
        rw [hη_norm, Real.sqrt_lt' one_pos, one_pow]
      constructor
      · rintro ⟨_, hlt, hdir⟩
        have hτeq : τ / |τ| = sgn := by
          simpa [hdir_tau, sgn] using congrArg (fun ζ : Metric.sphere (1 : HeisenbergGroupN 0) 1 ↦
            (ζ : HeisenbergGroupN 0).τ) hdir
        have hτ_sgn : τ = sgn * |τ| := by
          rw [← hτeq, div_mul_cancel₀ _ (abs_ne_zero.mpr hτ0)]
        rcases hτ_cases with hpos | hneg
        · have hsgn_1 : sgn = 1 := hpos
          have hsgn_pos : 0 < sgn := by linarith
          have hτ_pos : 0 < τ := by rw [hτ_sgn, hsgn_1, one_mul]; exact abs_pos.mpr hτ0
          have : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ_pos, (abs_of_pos hτ_pos ▸ hlt_iff.mp hlt)⟩
          simpa [J, hsgn_pos] using this
        · have hsgn_neg1 : sgn = -1 := hneg
          have hsgn_neg : ¬ 0 < sgn := by linarith
          have hτ_neg : τ < 0 := by rw [hτ_sgn, hsgn_neg1]; linarith [abs_pos.mpr hτ0]
          have : τ ∈ Set.Ioo (-1 : ℝ) 0 :=
            ⟨by linarith [abs_of_neg hτ_neg ▸ hlt_iff.mp hlt], hτ_neg⟩
          simpa [J, hsgn_neg] using this
      · intro hJ
        have hτ_lt1 : |τ| < 1 := by
          dsimp [J] at hJ; split_ifs at hJ
          · rw [abs_of_pos hJ.1]; exact hJ.2
          · rw [abs_of_neg hJ.2]; linarith [hJ.1]
        have hτ_eq_sgn : τ / |τ| = sgn := by
          dsimp [J] at hJ; rcases hτ_cases with hpos | hneg
          · have hsgn_1 : sgn = 1 := hpos
            have hsgn_pos : 0 < sgn := by linarith
            have hJ' : τ ∈ Set.Ioo (0 : ℝ) 1 := by
              rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hsgn_pos h)] at hJ
            rw [abs_of_pos hJ'.1, div_self hJ'.1.ne', hsgn_1]
          · have hsgn_neg1 : sgn = -1 := hneg
            have hsgn_neg : ¬ 0 < sgn := by linarith
            have hJ' : τ ∈ Set.Ioo (-1 : ℝ) 0 := by
              rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hsgn_neg)] at hJ
            rw [abs_of_neg hJ'.2, div_neg, div_self hJ'.2.ne, hsgn_neg1]
        refine ⟨hne1, hlt_iff.mpr hτ_lt1, Subtype.ext ?_⟩
        ext i <;> [exact Fin.elim0 i; exact Fin.elim0 i; exact hdir_tau.trans hτ_eq_sgn]
  have hfin0 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq,
      Measure.map_apply (PiLp.volume_preserving_toLp (Fin 0)).measurable MeasurableSet.univ,
      Set.preimage_univ, volume_pi, Measure.pi_univ]
    simp
  have hcone_meas : MeasurableSet
      {η : HeisenbergGroupN 0 |
        η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ ({ω} : Set _)} := by
    have hset : {η : HeisenbergGroupN 0 |
          η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ ({ω} : Set _)} =
        ({1}ᶜ : Set (HeisenbergGroupN 0)) ∩ {η | koranyiNorm η < 1} ∩
          koranyiDirection ⁻¹' {ω} := by
      ext η; simp [and_assoc]
    rw [hset]
    exact ((measurableSet_singleton _).compl.inter
      (measurableSet_lt measurable_koranyiNorm measurable_const)).inter
      (measurable_koranyiDirection (measurableSet_singleton ω))
  rw [koranyiSurfaceMeasure_apply (measurableSet_singleton ω),
    show {η : HeisenbergGroupN 0 |
        η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ ({ω} : Set _)} =
      measurableEquivProd.symm '' (measurableEquivProd.symm ⁻¹'
        {η : HeisenbergGroupN 0 |
          η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ ({ω} : Set _)})
      from (Set.image_preimage_eq _ measurableEquivProd.symm.surjective).symm]
  rw [Set.image_preimage_eq _ measurableEquivProd.symm.surjective, volume_def,
    Measure.map_apply measurableEquivProd.symm.measurable hcone_meas, hcone_eq,
    Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, hfin0]
  have hJ_vol : volume J = 1 := by dsimp [J]; split_ifs <;> simp [Real.volume_Ioo]
  rw [hJ_vol]
  change (2 : ℝ≥0∞) * (1 * (1 * 1)) = 2
  norm_num

/-- At $n = 0$, every pair of nonzero angular exponents yields the same `MemKoranyiMixedLp`. -/
theorem memKoranyiMixedLp_zero_iff_memKoranyiMixedLp {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : HeisenbergGroupN 0 → ε} {p pBar1 pBar2 : ℝ≥0∞}
    (hpBar1 : pBar1 ≠ 0) (hpBar2 : pBar2 ≠ 0) :
    MemKoranyiMixedLp f p pBar1 ↔ MemKoranyiMixedLp f p pBar2 := by
  have hfinite : Finite (Metric.sphere (1 : HeisenbergGroupN 0) 1) := by
    let e : Metric.sphere (1 : HeisenbergGroupN 0) 1 → Bool :=
      fun ω ↦ decide (0 < (ω : HeisenbergGroupN 0).τ)
    refine Finite.of_injective e fun ω₁ ω₂ h ↦ Subtype.ext ?_
    have h1 := abs_eq zero_le_one |>.mp (sphere_zero_tau_abs ω₁)
    have h2 := abs_eq zero_le_one |>.mp (sphere_zero_tau_abs ω₂)
    ext i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2]
      · exfalso
        have heq : decide ((0 : ℝ) < 1) = decide ((0 : ℝ) < -1) := by simpa [e, h1, h2] using h
        have hpos : (0 : ℝ) < -1 :=
          of_decide_eq_true (by rw [← heq]; exact decide_eq_true zero_lt_one)
        linarith
      · exfalso
        have heq : decide ((0 : ℝ) < -1) = decide ((0 : ℝ) < 1) := by simpa [e, h1, h2] using h
        have hpos : (0 : ℝ) < -1 :=
          of_decide_eq_true (by rw [heq]; exact decide_eq_true zero_lt_one)
        linarith
      · rw [h1, h2]
  have hinf_eq : ∀ {q : ℝ≥0∞} (hq : q ≠ 0) {g : HeisenbergGroupN 0 → ε},
      MemKoranyiMixedLp g p q ↔ MemKoranyiMixedLp g p ∞ := fun {q} hq {g} ↦ by
    refine ⟨fun hg ↦ ?_, fun hg ↦ hg.mono_exponent_right le_top⟩
    rw [memKoranyiMixedLp_iff]
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    have hpb := aestronglyMeasurable_koranyiPolarPullback_iff.mpr hg.aestronglyMeasurable
    have hsec : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂Measure.volumeIoiPow 1,
        eLpNorm (fun ω ↦ koranyiPolarPullback g (ω, r)) ∞ (koranyiSurfaceMeasure 0) ≤
          eLpNorm (fun ω ↦ koranyiPolarPullback g (ω, r)) q (koranyiSurfaceMeasure 0) := by
      filter_upwards [hpb.prodMk_right] with r hsm
      rw [eLpNorm_exponent_top hsm, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (ae_of_all _ fun ω ↦ ?_)
      rcases eq_or_ne q ∞ with rfl | hq_top
      · rw [eLpNorm_exponent_top hsm, eLpNormEssSup_eq_essSup_eNorm]
        by_contra hlt
        push Not at hlt
        have hae := ae_iff.mp (eNorm_ae_le_eLpNormEssSup
          (fun ω' ↦ koranyiPolarPullback g (ω', r)) (koranyiSurfaceMeasure 0))
        have hsub : ({ω} : Set _) ⊆ {a | ¬ ‖koranyiPolarPullback g (a, r)‖ₑ ≤
            eLpNormEssSup (fun ω' ↦ koranyiPolarPullback g (ω', r)) (koranyiSurfaceMeasure 0)} :=
          Set.singleton_subset_iff.mpr
            (not_le.mpr (by simpa [eLpNormEssSup_eq_essSup_eNorm] using hlt))
        have h0 : koranyiSurfaceMeasure 0 {ω} = 0 := measure_mono_null hsub hae
        rw [koranyiSurfaceMeasure_zero_singleton] at h0
        norm_num at h0
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hsm]
        have h1 : ‖koranyiPolarPullback g (ω, r)‖ₑ ^ q.toReal ≤
            ∫⁻ ω', ‖koranyiPolarPullback g (ω', r)‖ₑ ^ q.toReal ∂koranyiSurfaceMeasure 0 := by
          have hsing_val : ∫⁻ ω' in {ω}, ‖koranyiPolarPullback g (ω', r)‖ₑ ^ q.toReal
              ∂koranyiSurfaceMeasure 0 =
              ‖koranyiPolarPullback g (ω, r)‖ₑ ^ q.toReal * 2 := by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
              koranyiSurfaceMeasure_zero_singleton, smul_eq_mul, mul_comm]
          calc ‖koranyiPolarPullback g (ω, r)‖ₑ ^ q.toReal
              ≤ ‖koranyiPolarPullback g (ω, r)‖ₑ ^ q.toReal * 2 :=
                le_mul_of_one_le_right' (by norm_num)
            _ = ∫⁻ ω' in {ω}, ‖koranyiPolarPullback g (ω', r)‖ₑ ^ q.toReal
                  ∂koranyiSurfaceMeasure 0 := hsing_val.symm
            _ ≤ ∫⁻ ω', ‖koranyiPolarPullback g (ω', r)‖ₑ ^ q.toReal ∂koranyiSurfaceMeasure 0 :=
                  setLIntegral_le_lintegral _ _
        calc ‖koranyiPolarPullback g (ω, r)‖ₑ
            = (‖koranyiPolarPullback g (ω, r)‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
                rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
          _ ≤ (∫⁻ ω', ‖koranyiPolarPullback g (ω', r)‖ₑ ^ q.toReal
                ∂koranyiSurfaceMeasure 0) ^ (1 / q.toReal) :=
              ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hq_pos).le
    rw [eKoranyiMixedLpNorm_def, eMixedLpNorm_def]
    refine (eLpNorm_mono_eNorm_ae (p := p) (hpb.eLpNorm_prod_left (p := ∞)) ?_).trans_lt
      hg.eKoranyiMixedLpNorm_lt_top
    simpa only [eNorm_eq_self] using hsec
  exact (hinf_eq hpBar1).trans (hinf_eq hpBar2).symm

private lemma exists_smaller_ball_koranyiSurface {n : ℕ} [NeZero n]
    (ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ (koranyiSurfaceMeasure n).real (Metric.ball ω₀ r') < δ := by
  have htend := tendsto_ball_koranyiSurfaceMeasure_zero ω₀ (r / 2) (by positivity)
  have htend_real : Tendsto (fun k : ℕ ↦
      (koranyiSurfaceMeasure n).real (Metric.ball ω₀ (min (r / 2) (1 / (k + 1 : ℝ)))))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨k, hk⟩ := (htend_real.eventually (gt_mem_nhds hδ)).exists
  refine ⟨min (r / 2) (1 / (k + 1 : ℝ)), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith), hk⟩

private lemma exists_annulus_koranyiSurface {n : ℕ} [NeZero n]
    (ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ (Metric.ball ω₀ r \ Metric.closedBall ω₀ s).Nonempty := by
  have hpos : 0 < koranyiSurfaceMeasure n (Metric.ball ω₀ r) :=
    isOpen_ball.measure_pos _ ⟨ω₀, Metric.mem_ball_self hr⟩
  have hne : (Metric.ball ω₀ r \ {ω₀}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle := (measure_mono hempty).trans_eq (measure_singleton (μ := koranyiSurfaceMeasure n) ω₀)
    exact (not_le.mpr hpos) hle
  obtain ⟨ω, hω_ball, hω_ne⟩ := hne
  have hd_pos : 0 < dist ω ω₀ := dist_pos.mpr hω_ne
  have hd_lt : dist ω ω₀ < r := Metric.mem_ball.mp hω_ball
  refine ⟨dist ω ω₀ / 2, by positivity, by linarith, ⟨ω, hω_ball, ?_⟩⟩
  rw [Metric.mem_closedBall, not_le]; linarith

private lemma exists_pairwise_disjoint_koranyiSurface_annuli {n : ℕ} [NeZero n]
    (ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) :
    ∃ A : ℕ → Set (Metric.sphere (1 : HeisenbergGroupN n) 1),
      Pairwise (Disjoint on A) ∧ (∀ k, IsOpen (A k)) ∧ (∀ k, (A k).Nonempty) ∧
        (∀ k, (koranyiSurfaceMeasure n).real (A k) < δ k) := by
  let step : ∀ (r : ℝ), 0 < r → ∀ (d : ℝ), 0 < d →
      { p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < r ∧
        (koranyiSurfaceMeasure n).real (Metric.ball ω₀ p.1) < d ∧
        (Metric.ball ω₀ p.1 \ Metric.closedBall ω₀ p.2).Nonempty } := fun r hr d hd ↦
    let r' := (exists_smaller_ball_koranyiSurface ω₀ hr hd).choose
    have hr' := (exists_smaller_ball_koranyiSurface ω₀ hr hd).choose_spec
    let s' := (exists_annulus_koranyiSurface ω₀ hr'.1).choose
    have hs' := (exists_annulus_koranyiSurface ω₀ hr'.1).choose_spec
    ⟨(r', s'), hs'.1, hs'.2.1, hr'.2.1, hr'.2.2, hs'.2.2⟩
  let AnnData (k : ℕ) := { p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧
    (koranyiSurfaceMeasure n).real (Metric.ball ω₀ p.1) < δ k ∧
    (Metric.ball ω₀ p.1 \ Metric.closedBall ω₀ p.2).Nonempty }
  let annSeq : ∀ k : ℕ, AnnData k := fun k ↦ by
    induction k with
    | zero =>
      let p0 := step 1 zero_lt_one (δ 0) (hδ 0)
      exact ⟨p0.val, p0.property.1, p0.property.2.1, p0.property.2.2.2⟩
    | succ k prev =>
      let pk := step prev.val.2 prev.property.1 (δ (k + 1)) (hδ (k + 1))
      exact ⟨pk.val, pk.property.1, pk.property.2.1, pk.property.2.2.2⟩
  let r : ℕ → ℝ := fun k ↦ (annSeq k).val.1
  let s : ℕ → ℝ := fun k ↦ (annSeq k).val.2
  let A : ℕ → Set (Metric.sphere (1 : HeisenbergGroupN n) 1) :=
    fun k ↦ Metric.ball ω₀ (r k) \ Metric.closedBall ω₀ (s k)
  have hr_step : ∀ k, r (k + 1) < s k := fun k ↦
    (step (annSeq k).val.2 (annSeq k).property.1 (δ (k + 1)) (hδ (k + 1))).property.2.2.1
  have hr_mono : ∀ {j k : ℕ}, j < k → r k < s j := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjm | rfl
      · exact (hr_step m).trans ((annSeq m).property.2.1.trans (ih hjm))
      · exact hr_step j
  have hlt_disj : ∀ {j k : ℕ}, j < k → Disjoint (A j) (A k) := fun {j k} hjk ↦ by
    rw [Set.disjoint_left]; intro ω hωj hωk
    have h1 : s j < dist ω ω₀ := by simpa [A, Metric.mem_closedBall] using hωj.2
    linarith [Metric.mem_ball.mp hωk.1, hr_mono hjk]
  refine ⟨A, fun j k hjk ↦ (lt_or_gt_of_ne hjk).elim hlt_disj fun h ↦ (hlt_disj h).symm,
    fun k ↦ isOpen_ball.sdiff isClosed_closedBall, fun k ↦ (annSeq k).property.2.2.2, fun k ↦ ?_⟩
  have hle : (koranyiSurfaceMeasure n).real (A k) ≤
      (koranyiSurfaceMeasure n).real (Metric.ball ω₀ (r k)) :=
    ENNReal.toReal_mono (measure_ne_top (koranyiSurfaceMeasure n) _)
      (measure_mono Set.sdiff_subset)
  exact hle.trans_lt (annSeq k).property.2.2.1

/-- **Negative separation witness for $n \ge 1$**: for finite positive exponents
$0 < p < \infty$ and $0 < \bar p_1 < \bar p_2 < \infty$,
$L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n) \subsetneq
  L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$.
-/
theorem exists_memKoranyiMixedLp_not_memKoranyiMixedLp {n : ℕ} (hn : 1 ≤ n)
    {p pBar1 pBar2 : ℝ≥0∞} (hp0 : 0 < p) (hp : p < ∞)
    (hpBar1 : 0 < pBar1) (hpBar2 : pBar2 < ∞) (hlt : pBar1 < pBar2) :
    ∃ f : HeisenbergGroupN n → ℝ,
      MemKoranyiMixedLp f p pBar1 ∧ ¬ MemKoranyiMixedLp f p pBar2 := by
  have : NeZero n := ⟨by omega⟩
  let ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1 :=
    ⟨⟨0, 0, 1⟩, mem_sphere_one_iff.mpr (by rw [koranyiNorm_def]; simp)⟩
  let q1 : ℝ := pBar1.toReal
  let q2 : ℝ := pBar2.toReal
  have hq1_pos : 0 < q1 := ENNReal.toReal_pos hpBar1.ne' (hlt.trans hpBar2).ne
  have hq2_pos : 0 < q2 := ENNReal.toReal_pos (hpBar1.trans hlt).ne' hpBar2.ne
  have hq1_lt_q2 : q1 < q2 := ENNReal.toReal_strict_mono hpBar2.ne hlt
  let β : ℝ := 1 - q1 / q2
  have hβ_pos : 0 < β := sub_pos.mpr ((div_lt_one hq2_pos).mpr hq1_lt_q2)
  let δ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ) / β)
  obtain ⟨A, hA_disj, hA_open, hA_ne, hA_lt_δ⟩ := exists_pairwise_disjoint_koranyiSurface_annuli
    ω₀ δ (fun k ↦ Real.rpow_pos_of_pos zero_lt_two _)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (hA_open k).measurableSet
  have hA_pos : ∀ k, 0 < (koranyiSurfaceMeasure n).real (A k) := fun k ↦
    ENNReal.toReal_pos ((hA_open k).measure_ne_zero _ (hA_ne k))
      (measure_ne_top (koranyiSurfaceMeasure n) _)
  let c : ℕ → ℝ := fun k ↦ (koranyiSurfaceMeasure n).real (A k) ^ (-1 / q2)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ Real.rpow_pos_of_pos (hA_pos k) _
  let u : Metric.sphere (1 : HeisenbergGroupN n) 1 → ℝ :=
    fun ω ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ c k) ω
  have hu_meas : Measurable u := by
    have hsum : Tendsto (fun N : ℕ ↦ fun ω ↦ ∑ k ∈ Finset.range N, (A k).indicator (fun _ ↦ c k) ω)
        atTop (𝓝 u) := by
      rw [tendsto_pi_nhds]; intro ω
      by_cases hex : ∃ k, ω ∈ A k
      · obtain ⟨k₀, hk₀⟩ := hex
        have hsumm : Summable fun k : ℕ ↦ (A k).indicator (fun _ ↦ c k) ω :=
          summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
            have hnot : ω ∉ A k := fun hmem ↦
              Set.disjoint_left.mp (hA_disj (Ne.symm (by simpa using hk))) hk₀ hmem
            simp [hnot]
        exact hsumm.hasSum.tendsto_sum_nat
      · push Not at hex
        exact (summable_of_ne_finset_zero (s := ∅) fun k _ ↦ by simp [hex k]).hasSum.tendsto_sum_nat
    exact measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hA_meas k)) hsum
  have hu_enorm_rpow : ∀ (q : ℝ) (hq : 0 < q) (ω : Metric.sphere (1 : HeisenbergGroupN n) 1),
      ‖u ω‖ₑ ^ q = ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q)) ω := by
    intro q hq ω
    by_cases hex : ∃ k₀, ω ∈ A k₀
    · obtain ⟨k₀, hk₀⟩ := hex
      have huniq : ∀ k, k ≠ k₀ → (A k).indicator (fun _ ↦ c k) ω = 0 := fun k hk ↦ by
        simp [Set.disjoint_left.mp (hA_disj hk.symm) hk₀]
      have huniq_e : ∀ k, k ≠ k₀ →
          (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q)) ω = 0 := fun k hk ↦ by
        simp [Set.disjoint_left.mp (hA_disj hk.symm) hk₀]
      have hu_eq : u ω = c k₀ := by
        rw [show u ω = ∑' k, (A k).indicator (fun _ ↦ c k) ω from rfl,
          tsum_eq_single k₀ huniq, Set.indicator_of_mem hk₀]
      rw [hu_eq, tsum_eq_single k₀ huniq_e, Set.indicator_of_mem hk₀,
        Real.eNorm_eq_ofReal_abs, abs_of_pos (hc_pos k₀),
        ENNReal.ofReal_rpow_of_pos (hc_pos k₀)]
    · push Not at hex
      have hu0 : u ω = 0 := by simp [u, hex]
      simp [hu0, hex, ENNReal.zero_rpow_of_pos hq]
  have hu_L1 : MemLp u pBar1 (koranyiSurfaceMeasure n) := by
    rw [memLp_iff_eLpNorm_of_ne_zero hpBar1.ne',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpBar1.ne' (hlt.trans hpBar2).ne
      hu_meas.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq1_pos).le ?_
    have hu_rpow_eq : (fun ω ↦ ‖u ω‖ₑ ^ q1) =
        fun ω ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q1)) ω :=
      funext (hu_enorm_rpow q1 hq1_pos)
    rw [hu_rpow_eq, lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q1)) ω ∂koranyiSurfaceMeasure n ≤
        (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ by
      rw [lintegral_indicator (hA_meas k), setLIntegral_const,
        ← ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure n) (A k)),
        ← Measure.real, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hc_pos k).le _),
        show (1 / 2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, one_div,
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : c k ^ q1 * (koranyiSurfaceMeasure n).real (A k) =
          ((koranyiSurfaceMeasure n).real (A k)) ^ β := by
        dsimp [c, β]
        rw [← Real.rpow_mul (hA_pos k).le, ← Real.rpow_add_one (hA_pos k).ne']
        congr 1; ring
      rw [hpow]
      calc ((koranyiSurfaceMeasure n).real (A k)) ^ β
          ≤ (δ k) ^ β := Real.rpow_le_rpow (hA_pos k).le (hA_lt_δ k).le hβ_pos.le
        _ = (2 : ℝ) ^ (-(k : ℝ)) := by
            dsimp [δ]; rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hβ_pos.ne']
        _ = (1 / 2 : ℝ) ^ k := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
    have hsum_le : ∑' k : ℕ, ∫⁻ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q1)) ω
          ∂koranyiSurfaceMeasure n ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k :=
      tsum_le_tsum hterm
    have hgeom : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) = 2 := by
      rw [ENNReal.tsum_geometric, one_div]
      have hsub : (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ := by
        rw [← ENNReal.ofReal_one, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
            rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
      rw [hsub, inv_inv]
    exact (hsum_le.trans_lt (hgeom.symm ▸ ENNReal.ofNat_lt_top)).ne
  have hu_not_L2 : eLpNorm u pBar2 (koranyiSurfaceMeasure n) = ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (hpBar1.trans hlt).ne' hpBar2.ne
      hu_meas.aestronglyMeasurable]
    have hu_rpow_eq : (fun ω ↦ ‖u ω‖ₑ ^ q2) =
        fun ω ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q2)) ω :=
      funext (hu_enorm_rpow q2 hq2_pos)
    rw [hu_rpow_eq, lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q2)) ω ∂koranyiSurfaceMeasure n =
        1 := fun k ↦ by
      rw [lintegral_indicator (hA_meas k), setLIntegral_const,
        ← ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure n) (A k)),
        ← Measure.real, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hc_pos k).le _)]
      have hpow : c k ^ q2 * (koranyiSurfaceMeasure n).real (A k) = 1 := by
        dsimp [c]
        rw [← Real.rpow_mul (hA_pos k).le, neg_div, one_div, neg_mul,
          inv_mul_cancel₀ hq2_pos.ne', Real.rpow_neg_one, inv_mul_cancel₀ (hA_pos k).ne']
      rw [hpow, ENNReal.ofReal_one]
    simp_rw [hterm]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hq2_pos)]
  let v : ℝ → ℝ := (Set.Ioo (1 : ℝ) 2).indicator fun _ ↦ (1 : ℝ)
  have hv_meas : Measurable fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ) :=
    (measurable_const.indicator measurableSet_Ioo).comp measurable_subtypeVal
  have hv_mem : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p
      (Measure.volumeIoiPow (2 * n + 1)) := by
    rw [memLp_iff_eLpNorm_of_pos hp0]
    refine (eLpNorm_mono_ae (g := (Set.Iio (⟨2, by norm_num⟩ : Set.Ioi (0 : ℝ))).indicator
        fun _ ↦ (1 : ℝ)) hv_meas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)).trans_lt ?_
    · by_cases hr : (r : ℝ) ∈ Set.Ioo (1 : ℝ) 2
      · have hr2 : r ∈ Set.Iio (⟨2, by norm_num⟩ : Set.Ioi (0 : ℝ)) := hr.2
        simp [v, hr, hr2]
      · simp [v, hr]
    · rw [eLpNorm_indicator_const measurableSet_Iio.nullMeasurableSet hp0.ne' hp.ne, eNorm_one,
        one_mul, Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hv_pos : eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p
      (Measure.volumeIoiPow (2 * n + 1)) ≠ 0 := by
    intro h0
    have hae := (eLpNorm_eq_zero_iff hp0.ne').mp h0
    have hvol0 : Measure.volumeIoiPow (2 * n + 1) (Subtype.val ⁻¹' Set.Ioo (1 : ℝ) 2) = 0 := by
      refine measure_mono_null (fun r (hr : (r : ℝ) ∈ Set.Ioo (1 : ℝ) 2) ↦ ?_) (ae_iff.mp hae)
      have hne : v (r : ℝ) ≠ 0 := by dsimp [v]; rw [Set.indicator_of_mem hr]; exact one_ne_zero
      simpa using hne
    have hvol_pos : 0 < Measure.volumeIoiPow (2 * n + 1)
        (Subtype.val ⁻¹' Set.Ioo (1 : ℝ) 2) := by
      let h_ind : ℝ → ℝ≥0∞ := fun r ↦ if hr : 0 < r then
        (Subtype.val ⁻¹' Set.Ioo (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ≥0∞)) ⟨r, hr⟩ else 0
      have h_eq : ((Subtype.val ⁻¹' Set.Ioo (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
          fun r : Set.Ioi (0 : ℝ) ↦ h_ind (r : ℝ) := by
        ext r
        have hr : (0 : ℝ) < r := r.property
        simp [h_ind, hr]
        rfl
      rw [← lintegral_indicator_one (measurableSet_Ioo.preimage measurable_subtypeVal)]
      change 0 < ∫⁻ r : Set.Ioi (0 : ℝ), ((Subtype.val ⁻¹' Set.Ioo (1 : ℝ) 2).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) r) ∂Measure.volumeIoiPow (2 * n + 1)
      rw [h_eq, TauCeti.lintegral_volumeIoiPow (2 * n + 1) h_ind]
      have hge : ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) ≤
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) * h_ind r := by
        calc ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞)
            ≤ ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (2 * n + 1)) * h_ind r := by
              refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
              have hr_pos : 0 < r := zero_lt_one.trans hr.1
              have hpow1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (2 * n + 1)) := by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hr.1.le)
              simpa [h_ind, hr_pos, hr] using hpow1
          _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) * h_ind r :=
              lintegral_mono_set (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one))
      have h12 : (0 : ℝ≥0∞) < ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) := by simp [Real.volume_Ioo]
      exact h12.trans_le hge
    exact hvol_pos.ne' hvol0
  refine ⟨koranyiPolarTensor u v, memKoranyiMixedLp_koranyiPolarTensor hu_L1 hv_mem, fun h2 ↦ ?_⟩
  have hlt_top := h2.eKoranyiMixedLpNorm_lt_top
  rw [eKoranyiMixedLpNorm_koranyiPolarTensor hv_meas.aestronglyMeasurable p pBar2,
    hu_not_L2, ENNReal.top_mul hv_pos] at hlt_top
  exact (lt_self_iff_false ∞).mp hlt_top

end RegularityAndWitnesses

end HeisenbergGroupN
