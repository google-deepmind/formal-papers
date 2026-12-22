module

public import PaperLib.Analysis.Calculus.LiquidDrop.GamowMinimizer.SubfissionBinding

import PaperLib.Analysis.Calculus.LiquidDrop.SpecificBinding
import PaperLib.Analysis.Calculus.LiquidDrop.VolumeSplitting
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Truncation
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.BoundedVariation.Compactness

/-!
# Sub-Fission Concentration-Compactness and Existence of Gamow Minimizers

Unconditional proof (under standard Lean axioms) of sub-fission concentration-compactness modulo
translations (Frank–Lieb 2015, Lemma 2.3) and global minimizer existence up to and including the
Bohr–Wheeler binary fission threshold `ballFissionMass` (Frank–Nam 2021, Theorem 1.1):

1. **Strict-binding `BV(ℝ³)` concentration-compactness**:
   `exists_subseq_translate_isLiquidDropMinimizer_of_strict_binding` proves that at any target
   volume `Vlim > 0` satisfying strict two-part binding `E(Vlim) < E(m) + E(Vlim - m)` for all
   `m ∈ (0, Vlim)`, any sequence of Borel sets `Aseq k` with `volume (Aseq k) = .ofReal (Vseq k)`,
   `Vseq k → Vlim`, and `liquidDropEnergyReal (Aseq k) → E(Vlim)` admits a subsequence and
   translations converging globally in `L¹(ℝ³)` to a Gamow minimizer `Ωlim` at volume `Vlim`.
2. **Sub-fission minimizer existence (`0 < V ≤ ballFissionMass`)**:
   `exists_isLiquidDropMinimizer_of_le_ballFissionMass` splits at `V = ballFissionMass` into the
   spherical-optimality case `E(V) = E_ball(V)` (witnessed directly by `ball 0 (ballRadiusOfVolume
   V)`) and the strict-gap case `E(V) < E_ball(V)` (where `SubfissionBinding` supplies strict
   two-part binding for all `m ∈ (0, V)`).
3. **Strict sub-fission compactness of minimizers (`0 < Vlim < ballFissionMass`)**:
   `subfission_compactness_mod_translation` applies the general concentration-compactness theorem
   to sequences of minimizers at volumes `Vseq k → Vlim < ballFissionMass`.

## Main declarations

- `PaperLib.LiquidDrop.exists_subseq_translate_isLiquidDropMinimizer_of_strict_binding`
- `PaperLib.LiquidDrop.exists_isLiquidDropMinimizer_of_le_ballFissionMass`
- `PaperLib.LiquidDrop.subfission_compactness_mod_translation`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

/-! ### 1. Auxiliary Ground-State Continuity, Smooth Radial Weight, and `L¹` Upgrade -/

section Auxiliaries

private lemma liquidDropGroundState_le_rpow_five_thirds_mul_aux
    {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hle : V₁ ≤ V₂) :
    liquidDropGroundState V₂ ≤ (V₂ / V₁) ^ (5 / 3 : ℝ) * liquidDropGroundState V₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [div_self hV₁.ne', Real.one_rpow, one_mul]
  · have hV₂ : 0 < V₂ := hV₁.trans hlt
    let θ : ℝ := V₁ / V₂
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hV₁ hV₂, (div_lt_one hV₂).mpr hlt⟩
    have hlb := dilation_isoperimetric_le_liquidDropGroundState hV₂ hθ
    have hθV : θ * V₂ = V₁ := div_mul_cancel₀ V₁ hV₂.ne'
    rw [hθV] at hlb
    have hextr : (0 : ℝ) ≤ (1 - θ) * θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V₂ :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2.le) (by positivity))
        (ballPerimeterOfVolume_nonneg V₂)
    have hmul_le : θ ^ (5 / 3 : ℝ) * liquidDropGroundState V₂ ≤ liquidDropGroundState V₁ := by
      linarith
    have hinv : (V₂ / V₁) ^ (5 / 3 : ℝ) * θ ^ (5 / 3 : ℝ) = 1 := by
      dsimp only [θ]
      rw [← Real.mul_rpow (by positivity) (by positivity),
        div_mul_div_cancel₀ hV₁.ne', div_self hV₂.ne', Real.one_rpow]
    calc liquidDropGroundState V₂
        = ((V₂ / V₁) ^ (5 / 3 : ℝ) * θ ^ (5 / 3 : ℝ)) * liquidDropGroundState V₂ := by
          rw [hinv, one_mul]
      _ = (V₂ / V₁) ^ (5 / 3 : ℝ) * (θ ^ (5 / 3 : ℝ) * liquidDropGroundState V₂) := by ring
      _ ≤ (V₂ / V₁) ^ (5 / 3 : ℝ) * liquidDropGroundState V₁ :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)

private lemma continuousAt_liquidDropGroundState_of_pos {V₀ : ℝ} (hpos : 0 < V₀) :
    ContinuousAt liquidDropGroundState V₀ := by
  rw [continuousAt_iff_continuous_left_right]
  have hc : Continuous fun V : ℝ ↦
      max (V / V₀) 0 ^ (5 / 3 : ℝ) * liquidDropGroundState V₀ :=
    (((continuous_id.div_const V₀).max continuous_const).rpow_const
      fun _ ↦ Or.inr (by norm_num)).mul continuous_const
  have hc_lim : Tendsto (fun V : ℝ ↦
      max (V / V₀) 0 ^ (5 / 3 : ℝ) * liquidDropGroundState V₀)
      (𝓝 V₀) (𝓝 (liquidDropGroundState V₀)) := by
    have h0 : ContinuousAt (fun V : ℝ ↦
        max (V / V₀) 0 ^ (5 / 3 : ℝ) * liquidDropGroundState V₀) V₀ := hc.continuousAt
    rwa [ContinuousAt, div_self hpos.ne', max_eq_left zero_le_one, Real.one_rpow, one_mul] at h0
  refine ⟨?_, ?_⟩
  · rw [ContinuousWithinAt]
    have hlow : Tendsto (fun V : ℝ ↦ (V / V₀) ^ (5 / 3 : ℝ) * liquidDropGroundState V₀)
        (𝓝[≤] V₀) (𝓝 (liquidDropGroundState V₀)) := by
      refine (hc_lim.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with V (hV : 0 < V)
      rw [max_eq_left (div_pos hV hpos).le]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos), self_mem_nhdsWithin]
        with V (hV0 : 0 < V) (hVV0 : V ≤ V₀)
      have h53 := liquidDropGroundState_le_rpow_five_thirds_mul_aux hV0 hVV0
      have hinv : (V / V₀) ^ (5 / 3 : ℝ) * (V₀ / V) ^ (5 / 3 : ℝ) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          div_mul_div_cancel₀ hpos.ne', div_self hV0.ne', Real.one_rpow]
      calc (V / V₀) ^ (5 / 3 : ℝ) * liquidDropGroundState V₀
          ≤ (V / V₀) ^ (5 / 3 : ℝ) * ((V₀ / V) ^ (5 / 3 : ℝ) * liquidDropGroundState V) :=
            mul_le_mul_of_nonneg_left h53 (by positivity)
        _ = liquidDropGroundState V := by rw [← mul_assoc, hinv, one_mul]
    · filter_upwards [self_mem_nhdsWithin] with V hV using monotone_liquidDropGroundState hV
  · rw [ContinuousWithinAt]
    have hhigh : Tendsto (fun V : ℝ ↦ (V / V₀) ^ (5 / 3 : ℝ) * liquidDropGroundState V₀)
        (𝓝[≥] V₀) (𝓝 (liquidDropGroundState V₀)) := by
      refine (hc_lim.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with V (hV : 0 < V)
      rw [max_eq_left (div_pos hV hpos).le]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with V hV using monotone_liquidDropGroundState hV
    · filter_upwards [self_mem_nhdsWithin] with V hV
      exact liquidDropGroundState_le_rpow_five_thirds_mul_aux hpos hV

private lemma abs_volume_real_sub_le_symmDiff_aux
    {s t : Set (EuclideanSpace ℝ (Fin 3))} (hs_fin : volume s ≠ ⊤) (ht_fin : volume t ≠ ⊤) :
    |volume.real s - volume.real t| ≤ volume.real (s ∆ t) := by
  have hsd_fin : volume (s ∆ t) ≠ ⊤ :=
    ((measure_mono symmDiff_subset_union).trans_lt
      ((measure_union_le s t).trans_lt (ENNReal.add_lt_top.mpr ⟨hs_fin.lt_top, ht_fin.lt_top⟩))).ne
  have hside : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))},
      volume A ≠ ⊤ → volume B ≠ ⊤ → volume (A ∆ B) ≠ ⊤ →
      volume.real A - volume.real B ≤ volume.real (A ∆ B) := fun {A B} hA hB hAB ↦ by
    have hAB_sub : volume (A \ B) ≤ volume (A ∆ B) := measure_mono subset_union_left
    have hd_fin : volume (A \ B) ≠ ⊤ := (hAB_sub.trans_lt hAB.lt_top).ne
    have h1 : volume A ≤ volume B + volume (A \ B) := by
      refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le B (A \ B))
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hx, hxB⟩
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hd_fin⟩) h1
    rw [ENNReal.toReal_add hB hd_fin] at hr
    have hm := ENNReal.toReal_mono hAB hAB_sub
    simp only [measureReal_def] at hr hm ⊢
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hside hs_fin ht_fin hsd_fin,
    symmDiff_comm s t ▸ hside ht_fin hs_fin (symmDiff_comm s t ▸ hsd_fin)⟩

private def smoothRadialHeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + 1)

private lemma smoothRadialHeight_props :
    ContDiff ℝ (⊤ : ℕ∞) smoothRadialHeight ∧
      (∀ x, ‖fderiv ℝ smoothRadialHeight x‖ ≤ 1) ∧
      (∀ t : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 3) | smoothRadialHeight x ≤ t}) ∧
      (∀ k : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin 3)) k ⊆
        {x | smoothRadialHeight x ≤ (k : ℝ) + 2}) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) smoothRadialHeight := by
    change ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖x‖ ^ 2 + 1)
    exact ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x ↦
      (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + 1).ne'
  have h1d_lip : LipschitzWith 1 (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) := by
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1))
        (s / Real.sqrt (s ^ 2 + 1)) s := by
      have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
      exact (hpoly.sqrt (by positivity : (0 : ℝ) < s ^ 2 + 1).ne').congr_deriv (by field_simp)
    refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hd s).differentiableAt) fun s ↦ ?_
    rw [(hd s).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    refine (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_
    calc |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ Real.sqrt (s ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  have hnorm_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le x y
  have hlip : LipschitzWith 1 smoothRadialHeight := by
    change LipschitzWith 1 ((fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) ∘ fun x ↦ ‖x‖)
    simpa only [one_mul] using h1d_lip.comp hnorm_lip
  have hgrad (x : EuclideanSpace ℝ (Fin 3)) : ‖fderiv ℝ smoothRadialHeight x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  have hcpt (t : ℝ) : IsCompact {x : EuclideanSpace ℝ (Fin 3) | smoothRadialHeight x ≤ t} := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max t 0)).of_isClosed_subset
      (isClosed_le hcd.continuous continuous_const) fun x hx ↦ ?_
    change Real.sqrt (‖x‖ ^ 2 + 1) ≤ t at hx
    have ht_nn : 0 ≤ t := (Real.sqrt_nonneg _).trans hx
    have hsq : ‖x‖ ^ 2 + 1 ≤ t ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2)
    have hnorm : ‖x‖ ≤ t := (sq_le_sq₀ (norm_nonneg x) ht_nn).mp (by linarith)
    rw [mem_closedBall, dist_zero_right]
    exact hnorm.trans (le_max_left t 0)
  have hcb (k : ℕ) : closedBall (0 : EuclideanSpace ℝ (Fin 3)) k ⊆
      {x | smoothRadialHeight x ≤ (k : ℝ) + 2} := fun x hx ↦ by
    rw [mem_closedBall, dist_zero_right] at hx
    change Real.sqrt (‖x‖ ^ 2 + 1) ≤ (k : ℝ) + 2
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)]
    refine Real.sqrt_le_sqrt ?_
    have hxk : ‖x‖ ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact ⟨hcd, hgrad, hcpt, hcb⟩

private lemma tendsto_volume_sdiff_closedBall_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ volume (Ω \ closedBall 0 k)) atTop (𝓝 0) := by
  have hanti : Antitone fun k : ℕ ↦ Ω \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k :=
    fun _ _ hle ↦ sdiff_subset_sdiff Subset.rfl
      (closedBall_subset_closedBall (Nat.cast_le.mpr hle))
  have hempty : (⋂ k : ℕ, Ω \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_iInter] at hx
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    exact (hx k).2 (by rwa [mem_closedBall, dist_zero_right])
  have hlim := tendsto_measure_iInter_atTop
    (fun _ ↦ (hΩ_meas.diff measurableSet_closedBall).nullMeasurableSet) hanti
    ⟨0, ((measure_mono sdiff_subset).trans_lt hΩ_fin.lt_top).ne⟩
  rwa [hempty, measure_empty] at hlim

private lemma tendsto_symmDiff_of_local_and_volume_tendsto
    {B : ℕ → Set (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hB_fin : ∀ j, volume (B j) ≠ ⊤)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hloc : ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K →
      Tendsto (fun j ↦ volume ((B j ∆ Ω) ∩ K)) atTop (𝓝 0))
    (hvol : Tendsto (fun j ↦ volume.real (B j)) atTop (𝓝 (volume.real Ω))) :
    Tendsto (fun j ↦ volume (B j ∆ Ω)) atTop (𝓝 0) := by
  have hsd_fin (j : ℕ) : volume (B j ∆ Ω) ≠ ⊤ :=
    ((measure_mono symmDiff_subset_union).trans_lt
      ((measure_union_le (B j) Ω).trans_lt
        (ENNReal.add_lt_top.mpr ⟨(hB_fin j).lt_top, hΩ_fin.lt_top⟩))).ne
  have hreal_tendsto : Tendsto (fun j ↦ volume.real (B j ∆ Ω)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrem_enn := tendsto_volume_sdiff_closedBall_zero hΩ_meas hΩ_fin
    have hrem_real : Tendsto (fun k : ℕ ↦ volume.real (Ω \ closedBall 0 k)) atTop (𝓝 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hrem_enn
      rw [ENNReal.toReal_zero] at h1
      exact h1.congr fun _ ↦ rfl
    obtain ⟨k, hk⟩ := (hrem_real.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).exists
    set K := closedBall (0 : EuclideanSpace ℝ (Fin 3)) k
    have hK : IsCompact K := isCompact_closedBall 0 k
    have hlocK_real : Tendsto (fun j ↦ volume.real ((B j ∆ Ω) ∩ K)) atTop (𝓝 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hloc K hK)
      rw [ENNReal.toReal_zero] at h1
      exact h1.congr fun _ ↦ rfl
    have hBK_tendsto : Tendsto (fun j ↦ volume.real (B j ∩ K)) atTop (𝓝 (volume.real (Ω ∩ K))) := by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hlocK_real)
      rw [Real.dist_eq]
      have hsym_K : (B j ∩ K) ∆ (Ω ∩ K) = (B j ∆ Ω) ∩ K := by
        ext x
        by_cases h1 : x ∈ B j
        · by_cases h2 : x ∈ Ω
          · simp [mem_symmDiff, h1, h2]
          · simp [mem_symmDiff, h1, h2]
        · by_cases h2 : x ∈ Ω
          · simp [mem_symmDiff, h1, h2]
          · simp [mem_symmDiff, h1, h2]
      rw [← hsym_K]
      exact abs_volume_real_sub_le_symmDiff_aux
        ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
        ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
    have hΩ_sdiff_eq : volume.real (Ω \ K) = volume.real Ω - volume.real (Ω ∩ K) := by
      have hu : (Ω ∩ K) ∪ (Ω \ K) = Ω := inter_union_sdiff Ω K
      have hsum : volume.real (Ω ∩ K) + volume.real (Ω \ K) = volume.real Ω := by
        rw [← measureReal_union disjoint_inf_sdiff (hΩ_meas.diff measurableSet_closedBall)
          ((measure_mono inter_subset_left).trans_lt hΩ_fin.lt_top).ne
          ((measure_mono sdiff_subset).trans_lt hΩ_fin.lt_top).ne, hu]
      linarith
    have hB_sdiff_le (j : ℕ) :
        volume.real (B j \ K) = volume.real (B j) - volume.real (B j ∩ K) := by
      have hsum : volume.real (B j ∩ K) + volume.real (B j \ K) = volume.real (B j) := by
        have hK_meas : MeasurableSet K := measurableSet_closedBall
        have hadd := measure_inter_add_sdiff₀ (B j) hK_meas.nullMeasurableSet (μ := volume)
        have hfin1 : volume (B j ∩ K) ≠ ⊤ :=
          ((measure_mono inter_subset_left).trans_lt (hB_fin j).lt_top).ne
        have hfin2 : volume (B j \ K) ≠ ⊤ :=
          ((measure_mono sdiff_subset).trans_lt (hB_fin j).lt_top).ne
        have hr := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add hfin1 hfin2] at hr
        exact hr
      linarith
    have h_ub_tendsto :
        Tendsto (fun j ↦ volume.real ((B j ∆ Ω) ∩ K) +
            (volume.real (B j) - volume.real (B j ∩ K)) + volume.real (Ω \ K))
          atTop (𝓝 (2 * volume.real (Ω \ K))) := by
      have h1 := (hlocK_real.add (hvol.sub hBK_tendsto)).add_const (volume.real (Ω \ K))
      rwa [zero_add, ← hΩ_sdiff_eq, ← two_mul] at h1
    have h2_lt : 2 * volume.real (Ω \ K) < ε := by
      change volume.real (Ω \ K) < ε / 4 at hk
      linarith
    obtain ⟨N, hN⟩ := (eventually_atTop.mp (h_ub_tendsto.eventually (Iio_mem_nhds h2_lt)))
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : B j ∆ Ω ⊆ ((B j ∆ Ω) ∩ K) ∪ ((B j \ K) ∪ (Ω \ K)) := fun x hx ↦ by
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨hx, hxK⟩
      · rcases hx with ⟨hxB, _⟩ | ⟨hxΩ, _⟩
        · exact Or.inr (Or.inl ⟨hxB, hxK⟩)
        · exact Or.inr (Or.inr ⟨hxΩ, hxK⟩)
    have hmeas_le : volume (B j ∆ Ω) ≤
        volume ((B j ∆ Ω) ∩ K) + (volume (B j \ K) + volume (Ω \ K)) :=
      (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    have hf1 : volume ((B j ∆ Ω) ∩ K) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
    have hf2 : volume (B j \ K) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt (hB_fin j).lt_top).ne
    have hf3 : volume (Ω \ K) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt hΩ_fin.lt_top).ne
    have hreal_le : volume.real (B j ∆ Ω) ≤
        volume.real ((B j ∆ Ω) ∩ K) + volume.real (B j \ K) + volume.real (Ω \ K) := by
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hf1, ENNReal.add_ne_top.mpr ⟨hf2, hf3⟩⟩) hmeas_le
      rw [ENNReal.toReal_add hf1 (ENNReal.add_ne_top.mpr ⟨hf2, hf3⟩),
        ENNReal.toReal_add hf2 hf3] at hr
      simp only [measureReal_def] at hr ⊢
      linarith
    rw [hB_sdiff_le j] at hreal_le
    exact hreal_le.trans_lt (hN j hj)
  have h1 := ENNReal.tendsto_ofReal hreal_tendsto
  rwa [ENNReal.ofReal_zero, funext fun j ↦ ofReal_measureReal (hsd_fin j)] at h1

end Auxiliaries

/-! ### 2. Strict-Binding `BV(ℝ³)` Concentration-Compactness Modulo Translations -/

section StrictBindingCompactness

/-- **Strict-Binding `BV(ℝ³)` Concentration-Compactness Modulo Translations**: if `Vlim > 0`
satisfies strict two-part binding `E(Vlim) < E(m) + E(Vlim - m)` for all `m ∈ (0, Vlim)`, then
every sequence of Borel sets `Aseq k ⊆ ℝ³` of volumes `Vseq k → Vlim` (`Vseq k > 0`) whose
energies converge to `E(Vlim)` admits a subsequence `φ` and translation vectors `x` converging
globally in `L¹(ℝ³)` to a liquid-drop minimizer `Ωlim` at volume `Vlim`. -/
theorem exists_subseq_translate_isLiquidDropMinimizer_of_strict_binding
    {Vseq : ℕ → ℝ} {Vlim : ℝ} {Aseq : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
    (hVlim : 0 < Vlim)
    (hbind : ∀ m ∈ Set.Ioo 0 Vlim,
      liquidDropGroundState Vlim <
        liquidDropGroundState m + liquidDropGroundState (Vlim - m))
    (hV_tendsto : Tendsto Vseq atTop (𝓝 Vlim))
    (hVseq_pos : ∀ k, 0 < Vseq k)
    (hA_meas : ∀ k, MeasurableSet (Aseq k))
    (hA_vol : ∀ k, volume (Aseq k) = ENNReal.ofReal (Vseq k))
    (hA_Efin : ∀ k, liquidDropEnergy (Aseq k) ≠ ⊤)
    (hE_tendsto : Tendsto (fun k ↦ liquidDropEnergyReal (Aseq k)) atTop
      (𝓝 (liquidDropGroundState Vlim))) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (Ωlim : Set (EuclideanSpace ℝ (Fin 3))),
      StrictMono φ ∧ IsLiquidDropMinimizer Vlim Ωlim ∧
        Tendsto (fun k ↦ volume (((x k + ·) '' Aseq (φ k)) ∆ Ωlim)) atTop (𝓝 0) := by
  have hev_V1 : ∀ᶠ k in atTop, Vlim / 2 < Vseq k :=
    hV_tendsto.eventually (Ioi_mem_nhds (half_lt_self hVlim))
  have hev_V2 : ∀ᶠ k in atTop, Vseq k < 2 * Vlim :=
    hV_tendsto.eventually (Iio_mem_nhds (by linarith))
  have hev_E : ∀ᶠ k in atTop, liquidDropEnergyReal (Aseq k) < liquidDropGroundState Vlim + 1 :=
    hE_tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hev_V1.and hev_V2).and hev_E)
  let A₀ : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n ↦ Aseq (n + K₀)
  let V₀ : ℕ → ℝ := fun n ↦ Vseq (n + K₀)
  set Pmax : ℝ := liquidDropGroundState Vlim + 1
  have hPmax_pos : 0 < Pmax := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  set m₀ : ℝ :=
    ((36 * Real.pi) ^ (1 / 3 : ℝ) * (Vlim / 2) / (1024 * (Pmax + 4 * Vlim))) ^ 3
  have hm₀_pos : 0 < m₀ := by positivity
  have htrans_seq (n : ℕ) : ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      (∃ y : EuclideanSpace ℝ (Fin 3), B = (y + ·) '' A₀ n) ∧
      MeasurableSet B ∧ volume B = ENNReal.ofReal (V₀ n) ∧
      m₀ ≤ volume.real (B ∩ ball 0 2) ∧
      liquidDropEnergy B ≠ ⊤ ∧
      liquidDropEnergyReal B = liquidDropEnergyReal (A₀ n) ∧
      (perimeter volume ⊤ B).toReal ≤ Pmax := by
    obtain ⟨⟨hV_lb, hV_ub⟩, hE_ub⟩ := hK₀ (n + K₀) (Nat.le_add_left K₀ n)
    have hVn_pos : 0 < V₀ n := hVseq_pos (n + K₀)
    have hm_n : MeasurableSet (A₀ n) := hA_meas (n + K₀)
    have hv_n : volume (A₀ n) = ENNReal.ofReal (V₀ n) := hA_vol (n + K₀)
    have hpos_n : 0 < volume (A₀ n) := hv_n ▸ ENNReal.ofReal_pos.mpr hVn_pos
    have hfin_n : volume (A₀ n) ≠ ⊤ := hv_n ▸ ENNReal.ofReal_ne_top
    have hvr_n : volume.real (A₀ n) = V₀ n := by
      rw [measureReal_def, hv_n, ENNReal.toReal_ofReal hVn_pos.le]
    have hEfin_n : liquidDropEnergy (A₀ n) ≠ ⊤ := hA_Efin (n + K₀)
    have hPfin_n : perimeter volume ⊤ (A₀ n) ≠ ⊤ := fun htop ↦
      hEfin_n (by rw [liquidDropEnergy_def, htop, top_add])
    have hDfin_n : coulombEnergy (A₀ n) ≠ ⊤ := coulombEnergy_ne_top hm_n.nullMeasurableSet hfin_n
    have hP_le : (perimeter volume ⊤ (A₀ n)).toReal ≤ Pmax := by
      have hadd := liquidDropEnergyReal_eq_add hPfin_n hDfin_n
      have hDnn := coulombEnergyReal_nonneg (A₀ n)
      change liquidDropEnergyReal (A₀ n) < Pmax at hE_ub
      linarith
    obtain ⟨c, hc⟩ := exists_center_volume_inter_ball_ge hm_n hpos_n hfin_n hPfin_n
    have hm₀_le_c : m₀ ≤ volume.real (A₀ n ∩ ball c 2) := by
      have hbase :
          (36 * Real.pi) ^ (1 / 3 : ℝ) * (Vlim / 2) / (1024 * (Pmax + 4 * Vlim)) ≤
            (36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real (A₀ n) /
              (1024 * ((perimeter volume ⊤ (A₀ n)).toReal + 2 * volume.real (A₀ n))) := by
        rw [hvr_n, div_le_div_iff₀ (by positivity) (by positivity)]
        have hcP_nn : (0 : ℝ) ≤ (36 * Real.pi) ^ (1 / 3 : ℝ) := by positivity
        have hP_nn : 0 ≤ (perimeter volume ⊤ (A₀ n)).toReal := ENNReal.toReal_nonneg
        change Vlim / 2 < V₀ n at hV_lb
        have hquad :
            Vlim / 2 * (1024 * ((perimeter volume ⊤ (A₀ n)).toReal + 2 * V₀ n)) ≤
              V₀ n * (1024 * (Pmax + 4 * Vlim)) := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hquad hcP_nn
        linarith
      exact (pow_le_pow_left₀ (by positivity) hbase 3).trans hc
    let B : Set (EuclideanSpace ℝ (Fin 3)) := (-c + ·) '' A₀ n
    have hB_meas : MeasurableSet B := by
      dsimp only [B]
      rw [Set.image_add_left, neg_neg]
      exact hm_n.preimage (measurable_const_add c)
    have hB_vol : volume B = ENNReal.ofReal (V₀ n) := by
      dsimp only [B]
      rw [Set.image_add_left, neg_neg, measure_preimage_add volume c, hv_n]
    have hB_E : liquidDropEnergy B = liquidDropEnergy (A₀ n) :=
      liquidDropEnergy_image_add_left (A₀ n) (-c)
    have hB_P_le : (perimeter volume ⊤ B).toReal ≤ Pmax := by
      have hB_fin_loc : volume B ≠ ⊤ := hB_vol ▸ ENNReal.ofReal_ne_top
      have hB_Efin_loc : liquidDropEnergy B ≠ ⊤ := hB_E ▸ hEfin_n
      have hB_Pfin_loc : perimeter volume ⊤ B ≠ ⊤ := fun htop ↦
        hB_Efin_loc (by rw [liquidDropEnergy_def, htop, top_add])
      have hB_Dfin_loc : coulombEnergy B ≠ ⊤ :=
        coulombEnergy_ne_top hB_meas.nullMeasurableSet hB_fin_loc
      have hadd_B := liquidDropEnergyReal_eq_add hB_Pfin_loc hB_Dfin_loc
      have hEB_eq : liquidDropEnergyReal B = liquidDropEnergyReal (A₀ n) := by
        simp only [liquidDropEnergyReal_def, hB_E]
      have hDnn_B := coulombEnergyReal_nonneg B
      change liquidDropEnergyReal (A₀ n) < Pmax at hE_ub
      linarith
    have hB_ball : volume.real (B ∩ ball 0 2) = volume.real (A₀ n ∩ ball c 2) := by
      have himg : B ∩ ball 0 2 = (-c + ·) '' (A₀ n ∩ ball c 2) := by
        ext z
        simp only [B, mem_inter_iff, mem_image, mem_ball, dist_eq_norm, sub_zero]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hnorm⟩
          exact ⟨w, ⟨hw, by simpa [sub_eq_add_neg, add_comm] using hnorm⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hnorm⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, by simpa [sub_eq_add_neg, add_comm] using hnorm⟩
      rw [himg, Set.image_add_left, neg_neg, measureReal_def, measure_preimage_add volume c,
        ← measureReal_def]
    refine ⟨B, ⟨-c, rfl⟩, hB_meas, hB_vol, hB_ball ▸ hm₀_le_c, hB_E ▸ hEfin_n, ?_, hB_P_le⟩
    simp only [liquidDropEnergyReal_def, hB_E]
  choose Bseq hB_shift hB_meas hB_vol hB_ball hB_Efin hB_Eeq hB_Pbound using htrans_seq
  choose yseq hyseq using hB_shift
  let M_per : ℝ≥0 := ⟨Pmax, hPmax_pos.le⟩
  have hB_P_enn (n : ℕ) : perimeter volume ⊤ (Bseq n) ≤ (M_per : ℝ≥0∞) := by
    have hPfin : perimeter volume ⊤ (Bseq n) ≠ ⊤ := fun htop ↦
      hB_Efin n (by rw [liquidDropEnergy_def, htop, top_add])
    rw [← ENNReal.ofReal_toReal hPfin, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hB_Pbound n)
  obtain ⟨Ωlim, hΩlim_meas, ψ, hψ_mono, hloc_conv⟩ :=
    exists_subseq_tendsto_measure_symmDiff_inter_of_perimeter_le (μ := volume) (Ω := ⊤)
      (fun n ↦ (hB_meas n).nullMeasurableSet)
      (fun K _ _ ↦ ⟨⊤, subset_univ K, le_rfl, M_per, hB_P_enn⟩)
  set B : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ Bseq (ψ j)
  set Vj : ℕ → ℝ := fun j ↦ V₀ (ψ j)
  have hφ_shift_mono : StrictMono fun j : ℕ ↦ ψ j + K₀ :=
    fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) K₀
  have hVj_tendsto : Tendsto Vj atTop (𝓝 Vlim) :=
    hV_tendsto.comp hφ_shift_mono.tendsto_atTop
  have hEB_tendsto : Tendsto (fun j ↦ liquidDropEnergyReal (B j)) atTop
      (𝓝 (liquidDropGroundState Vlim)) := by
    have h1 := hE_tendsto.comp hφ_shift_mono.tendsto_atTop
    exact h1.congr fun j ↦ (hB_Eeq (ψ j)).symm
  have hVj_pos (j : ℕ) : 0 < Vj j := hVseq_pos (ψ j + K₀)
  have hVj_ub (j : ℕ) : Vj j < 2 * Vlim :=
    ((hK₀ (ψ j + K₀) (Nat.le_add_left K₀ (ψ j))).1).2
  have hB_fin (j : ℕ) : volume (B j) ≠ ⊤ := (hB_vol (ψ j)) ▸ ENNReal.ofReal_ne_top
  have hB_vreal (j : ℕ) : volume.real (B j) = Vj j := by
    rw [measureReal_def, hB_vol (ψ j), ENNReal.toReal_ofReal (hVj_pos j).le]
  have hsymm_inter (S : Set (EuclideanSpace ℝ (Fin 3))) (j : ℕ) :
      (B j ∩ S) ∆ (Ωlim ∩ S) = (B j ∆ Ωlim) ∩ S := by
    ext z
    by_cases h1 : z ∈ B j
    · by_cases h2 : z ∈ Ωlim
      · simp [mem_symmDiff, h1, h2]
      · simp [mem_symmDiff, h1, h2]
    · by_cases h2 : z ∈ Ωlim
      · simp [mem_symmDiff, h1, h2]
      · simp [mem_symmDiff, h1, h2]
  have hvol_K_tendsto (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K) :
      Tendsto (fun j ↦ volume.real (B j ∩ K)) atTop (𝓝 (volume.real (Ωlim ∩ K))) := by
    have hconvK := hloc_conv K hK (subset_univ K)
    have hrealK : Tendsto (fun j ↦ volume.real ((B j ∩ K) ∆ (Ωlim ∩ K))) atTop (𝓝 0) := by
      simp_rw [hsymm_inter]
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconvK
      rw [ENNReal.toReal_zero] at h1
      exact h1.congr fun _ ↦ rfl
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hrealK)
    rw [Real.dist_eq]
    exact abs_volume_real_sub_le_symmDiff_aux
      ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
      ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
  have hΩlim_vol_le : volume Ωlim ≤ ENNReal.ofReal Vlim := by
    have hk_le (k : ℕ) : volume (Ωlim ∩ closedBall 0 k) ≤ ENNReal.ofReal Vlim := by
      have hlimk := hvol_K_tendsto (closedBall 0 k) (isCompact_closedBall 0 k)
      have hr : volume.real (Ωlim ∩ closedBall 0 k) ≤ Vlim :=
        le_of_tendsto_of_tendsto hlimk hVj_tendsto <| Eventually.of_forall fun j ↦ by
          rw [← hB_vreal j]
          exact measureReal_mono inter_subset_left (hB_fin j)
      rw [← ofReal_measureReal
        ((measure_mono inter_subset_right).trans_lt
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) k).measure_lt_top).ne]
      exact ENNReal.ofReal_le_ofReal hr
    have hunion : (⋃ k : ℕ, Ωlim ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k) = Ωlim := by
      ext z
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
      exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦
        let ⟨k, hk⟩ := exists_nat_ge ‖z‖
        ⟨k, hz, hk⟩⟩
    have hmono_k : Monotone fun k : ℕ ↦ Ωlim ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k :=
      fun _ _ hle ↦ inter_subset_inter_right Ωlim
        (closedBall_subset_closedBall (Nat.cast_le.mpr hle))
    rw [← hunion]
    exact le_of_tendsto (tendsto_measure_iUnion_atTop hmono_k) (Eventually.of_forall hk_le)
  have hΩlim_fin : volume Ωlim ≠ ⊤ := (hΩlim_vol_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hm₀_le_Ωlim : m₀ ≤ volume.real Ωlim := by
    have hlim2 := hvol_K_tendsto (closedBall 0 2) (isCompact_closedBall 0 2)
    have hge : m₀ ≤ volume.real (Ωlim ∩ closedBall 0 2) :=
      ge_of_tendsto hlim2 <| Eventually.of_forall fun j ↦
        (hB_ball (ψ j)).trans <| measureReal_mono
          (inter_subset_inter_right (B j) ball_subset_closedBall)
          ((measure_mono inter_subset_right).trans_lt
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).measure_lt_top).ne
    exact hge.trans (measureReal_mono inter_subset_left hΩlim_fin)
  have hΩlim_vreal_le : volume.real Ωlim ≤ Vlim := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΩlim_vol_le
    rwa [ENNReal.toReal_ofReal hVlim.le, ← measureReal_def] at hr
  have hΩlim_vreal_eq : volume.real Ωlim = Vlim := by
    rcases lt_or_eq_of_le hΩlim_vreal_le with hm_lt | heq
    · exfalso
      set m_in := volume.real Ωlim
      have hm_in_pos : 0 < m_in := hm₀_pos.trans_le hm₀_le_Ωlim
      have hVm_pos : 0 < Vlim - m_in := sub_pos.mpr hm_lt
      set gap := liquidDropGroundState m_in + liquidDropGroundState (Vlim - m_in) -
        liquidDropGroundState Vlim
      have hgap_pos : 0 < gap := sub_pos.mpr (hbind m_in ⟨hm_in_pos, hm_lt⟩)
      let F : ℝ → ℝ := fun u ↦ liquidDropGroundState u + liquidDropGroundState (Vlim - u)
      have hF_cont : ContinuousAt F m_in :=
        (continuousAt_liquidDropGroundState_of_pos hm_in_pos).add
          ((continuousAt_liquidDropGroundState_of_pos hVm_pos).comp
            (continuous_const.sub continuous_id).continuousAt)
      obtain ⟨δ₁, hδ₁_pos, hF_near⟩ :=
        Metric.continuousAt_iff.mp hF_cont (gap / 4) (by positivity)
      let δ : ℝ := min δ₁ (min m_in (Vlim - m_in) / 2)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos (lt_min hm_in_pos hVm_pos))
      have hrem_enn := tendsto_volume_sdiff_closedBall_zero hΩlim_meas hΩlim_fin
      have hrem_real :
          Tendsto (fun k : ℕ ↦ volume.real (Ωlim \ closedBall 0 k)) atTop (𝓝 0) := by
        have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hrem_enn
        rw [ENNReal.toReal_zero] at h1
        exact h1.congr fun _ ↦ rfl
      obtain ⟨k₀, hk₀⟩ :=
        (hrem_real.eventually (Iio_mem_nhds (half_pos hδ_pos))).exists
      obtain ⟨hg_cd, hg_grad, hg_cpt, hg_cb⟩ := smoothRadialHeight_props
      let S : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun t ↦ {z | smoothRadialHeight z ≤ t}
      have hS_meas (t : ℝ) : MeasurableSet (S t) := (hg_cpt t).measurableSet
      have hrad_cut (j : ℕ) : ∃ m : ℝ → ℝ,
          Measurable m ∧ (∀ t, 0 ≤ m t) ∧ Integrable m volume ∧ ∫ t, m t ≤ 4 * Vlim ∧
          ∀ᵐ t : ℝ,
            liquidDropGroundState (volume.real (B j ∩ S t)) +
                liquidDropGroundState (volume.real (B j) - volume.real (B j ∩ S t)) ≤
              liquidDropEnergyReal (B j) + m t := by
        have hBj_P : perimeter volume ⊤ (B j) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
          hB_Efin (ψ j) (by rw [liquidDropEnergy_def, htop, top_add])
        have hg_int : IntegrableOn (fun z ↦ ‖fderiv ℝ smoothRadialHeight z‖) (B j) volume :=
          (integrableOn_const (hB_fin j) (C := (1 : ℝ))).mono'
            (hg_cd.continuous_fderiv (by simp)).norm.aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hg_grad z)
        obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ :=
          PaperLib.Geometry.MeasureTheory.exists_integrable_perimeter_sublevel_add_superlevel_le
            (hB_meas (ψ j)).nullMeasurableSet hBj_P hg_cd hg_int
        have hint_le : 2 * ∫ z in B j, ‖fderiv ℝ smoothRadialHeight z‖ ≤ 4 * Vlim := by
          have h1 : ∫ z in B j, ‖fderiv ℝ smoothRadialHeight z‖ ≤ volume.real (B j) := by
            calc ∫ z in B j, ‖fderiv ℝ smoothRadialHeight z‖
                ≤ ∫ _ in B j, (1 : ℝ) := setIntegral_mono_ae_restrict hg_int
                  (integrableOn_const (hB_fin j)) (Eventually.of_forall hg_grad)
              _ = volume.real (B j) := by rw [setIntegral_const, smul_eq_mul, mul_one]
          have hvj := hVj_ub j
          rw [← hB_vreal j] at hvj
          linarith
        refine ⟨m, hm1, hm2, hm3, hm4.trans hint_le,
          hm5.mono fun t ⟨hP_in, hP_out, hP_add⟩ ↦ ?_⟩
        set Bin := B j ∩ S t
        set Bout := B j ∩ {z | t < smoothRadialHeight z}
        have hm_in_s : MeasurableSet Bin := (hB_meas (ψ j)).inter (hS_meas t)
        have hm_out_s : MeasurableSet Bout :=
          (hB_meas (ψ j)).inter (measurableSet_lt measurable_const hg_cd.continuous.measurable)
        have hfin_in : volume Bin ≠ ⊤ :=
          ((measure_mono inter_subset_left).trans_lt (hB_fin j).lt_top).ne
        have hfin_out : volume Bout ≠ ⊤ :=
          ((measure_mono inter_subset_left).trans_lt (hB_fin j).lt_top).ne
        have hd_io : Disjoint Bin Bout :=
          disjoint_left.mpr fun z h1 h2 ↦
            not_lt_of_ge (show smoothRadialHeight z ≤ t from h1.2)
              (show t < smoothRadialHeight z from h2.2)
        have hu_io : Bin ∪ Bout = B j := by
          ext z
          simp only [Bin, Bout, S, mem_union, mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hz ↦ (le_or_gt (smoothRadialHeight z) t).imp
              (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩)⟩
        have hv_out_eq : volume.real Bout = volume.real (B j) - volume.real Bin := by
          have hsum : volume.real Bin + volume.real Bout = volume.real (B j) := by
            rw [← measureReal_union hd_io hm_out_s hfin_in hfin_out, hu_io]
          linarith
        have hD_in : coulombEnergy Bin ≠ ⊤ := coulombEnergy_ne_top hm_in_s.nullMeasurableSet hfin_in
        have hD_out : coulombEnergy Bout ≠ ⊤ :=
          coulombEnergy_ne_top hm_out_s.nullMeasurableSet hfin_out
        have hD_Bj : coulombEnergy (B j) ≠ ⊤ :=
          coulombEnergy_ne_top (hB_meas (ψ j)).nullMeasurableSet (hB_fin j)
        have hD_le : coulombEnergyReal Bin + coulombEnergyReal Bout ≤ coulombEnergyReal (B j) := by
          have hinter0 : volume (Bin ∩ Bout) = 0 := by
            rw [hd_io.eq_bot, bot_eq_empty, measure_empty]
          have hJ_fin := coulombInteraction_ne_top hm_in_s.nullMeasurableSet hfin_in
            hm_out_s.nullMeasurableSet hfin_out
          have hsplit : coulombEnergyReal (B j) =
              coulombEnergyReal Bin + coulombEnergyReal Bout +
                (coulombInteraction Bin Bout).toReal := by
            rw [coulombEnergyReal_def, ← hu_io,
              coulombEnergy_union hm_out_s.nullMeasurableSet hinter0,
              ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hD_in, hD_out⟩) hJ_fin,
              ENNReal.toReal_add hD_in hD_out, ← coulombEnergyReal_def, ← coulombEnergyReal_def]
          linarith [ENNReal.toReal_nonneg (a := coulombInteraction Bin Bout)]
        have hgs_in : liquidDropGroundState (volume.real Bin) ≤ liquidDropEnergyReal Bin := by
          have hEfin_in : liquidDropEnergy Bin ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hP_in.ne, hD_in⟩
          have hv_in : volume Bin = ENNReal.ofReal (volume.real Bin) :=
            (ofReal_measureReal hfin_in).symm
          exact ENNReal.toReal_mono hEfin_in
            (iInf_le_of_le Bin (iInf_le_of_le hm_in_s (iInf_le _ hv_in)))
        have hgs_out : liquidDropGroundState (volume.real Bout) ≤ liquidDropEnergyReal Bout := by
          have hEfin_out : liquidDropEnergy Bout ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hP_out.ne, hD_out⟩
          have hv_out : volume Bout = ENNReal.ofReal (volume.real Bout) :=
            (ofReal_measureReal hfin_out).symm
          exact ENNReal.toReal_mono hEfin_out
            (iInf_le_of_le Bout (iInf_le_of_le hm_out_s (iInf_le _ hv_out)))
        rw [← hv_out_eq]
        have h1 := liquidDropEnergyReal_eq_add hP_in.ne hD_in
        have h2 := liquidDropEnergyReal_eq_add hP_out.ne hD_out
        have h3 := liquidDropEnergyReal_eq_add hBj_P.ne hD_Bj
        change (perimeter volume ⊤ Bin).toReal + (perimeter volume ⊤ Bout).toReal ≤
          (perimeter volume ⊤ (B j)).toReal + m t at hP_add
        linarith
      choose mj hmj_meas hmj_nn hmj_int hmj_le hae_cut using hrad_cut
      have hae_all : ∀ᵐ t : ℝ, ∀ j : ℕ,
          liquidDropGroundState (volume.real (B j ∩ S t)) +
              liquidDropGroundState (volume.real (B j) - volume.real (B j ∩ S t)) ≤
            liquidDropEnergyReal (B j) + mj j t :=
        ae_all_iff.mpr hae_cut
      set T : ℝ := (k₀ : ℝ) + 2
      set L : ℝ := 16 * (Vlim + 1) / gap
      have hL_pos : 0 < L := by positivity
      let G : ℕ → ℝ → ℝ≥0∞ := fun j t ↦ ENNReal.ofReal (mj j t)
      have hG_meas (j : ℕ) : Measurable (G j) := ENNReal.measurable_ofReal.comp (hmj_meas j)
      have hG_int_ub (j : ℕ) : ∫⁻ t in Ioo T (T + L), G j t ≤ ENNReal.ofReal (4 * Vlim) := by
        calc ∫⁻ t in Ioo T (T + L), G j t
            ≤ ∫⁻ t, ENNReal.ofReal (mj j t) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ t, mj j t) :=
              (ofReal_integral_eq_lintegral_ofReal (hmj_int j) (ae_of_all _ (hmj_nn j))).symm
          _ ≤ ENNReal.ofReal (4 * Vlim) := ENNReal.ofReal_le_ofReal (hmj_le j)
      have hfatou : (∫⁻ t in Ioo T (T + L), liminf (fun j ↦ G j t) atTop) ≤
          ENNReal.ofReal (4 * Vlim) :=
        (lintegral_liminf_le hG_meas).trans
          ((liminf_le_liminf (Eventually.of_forall hG_int_ub)).trans_eq
            (tendsto_const_nhds (x := ENNReal.ofReal (4 * Vlim))).liminf_eq)
      have hnot_big : ¬ ∀ᵐ t ∂volume.restrict (Ioo T (T + L)),
          ENNReal.ofReal (gap / 4) < liminf (fun j ↦ G j t) atTop := by
        intro hall_big
        have hlb : ENNReal.ofReal (4 * (Vlim + 1)) ≤
            ∫⁻ t in Ioo T (T + L), liminf (fun j ↦ G j t) atTop := by
          calc ENNReal.ofReal (4 * (Vlim + 1))
              = ENNReal.ofReal (gap / 4) * volume (Ioo T (T + L)) := by
                rw [Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                dsimp only [L]
                field_simp [hgap_pos.ne']
                ring
            _ = ∫⁻ _ in Ioo T (T + L), ENNReal.ofReal (gap / 4) := by rw [setLIntegral_const]
            _ ≤ ∫⁻ t in Ioo T (T + L), liminf (fun j ↦ G j t) atTop :=
                lintegral_mono_ae (hall_big.mono fun _ h ↦ h.le)
        have hcontra :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlb.trans hfatou)
        linarith
      have hex_t₀ : ∃ t₀ ∈ Ioo T (T + L),
          liminf (fun j ↦ G j t₀) atTop ≤ ENNReal.ofReal (gap / 4) ∧
          ∀ j : ℕ,
            liquidDropGroundState (volume.real (B j ∩ S t₀)) +
                liquidDropGroundState (volume.real (B j) - volume.real (B j ∩ S t₀)) ≤
              liquidDropEnergyReal (B j) + mj j t₀ := by
        by_contra! hall_bad
        refine hnot_big ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_all]
          with t htIoo htall
        by_contra! hle
        obtain ⟨j, hj⟩ := hall_bad t htIoo hle
        exact not_le_of_gt hj (htall j)
      obtain ⟨t₀, ht₀_mem, hliminf_t₀, hcut_t₀⟩ := hex_t₀
      set u₀ := volume.real (Ωlim ∩ S t₀)
      have hu₀_le : u₀ ≤ m_in := measureReal_mono inter_subset_left hΩlim_fin
      have hu₀_gt : m_in - δ / 2 < u₀ := by
        have hsub_cb : Ωlim ∩ closedBall 0 k₀ ⊆ Ωlim ∩ S t₀ :=
          inter_subset_inter_right Ωlim
            ((hg_cb k₀).trans fun _ hz ↦ le_trans hz ht₀_mem.1.le)
        have hcb_le : volume.real (Ωlim ∩ closedBall 0 k₀) ≤ u₀ :=
          measureReal_mono hsub_cb ((measure_mono inter_subset_left).trans_lt hΩlim_fin.lt_top).ne
        have hsum_k₀ :
            volume.real (Ωlim ∩ closedBall 0 k₀) + volume.real (Ωlim \ closedBall 0 k₀) = m_in := by
          rw [← measureReal_union disjoint_inf_sdiff (hΩlim_meas.diff measurableSet_closedBall)
            ((measure_mono inter_subset_left).trans_lt hΩlim_fin.lt_top).ne
            ((measure_mono sdiff_subset).trans_lt hΩlim_fin.lt_top).ne,
            inter_union_sdiff Ωlim (closedBall 0 k₀)]
        change volume.real (Ωlim \ closedBall 0 k₀) < δ / 2 at hk₀
        linarith
      have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
      have hδ_le_min : δ ≤ min m_in (Vlim - m_in) / 2 := min_le_right _ _
      have hmin_le1 : min m_in (Vlim - m_in) ≤ m_in := min_le_left _ _
      have hu₀_pos : 0 < u₀ := by linarith
      have hVu₀_pos : 0 < Vlim - u₀ := by linarith
      have hdist_u₀ : dist u₀ m_in < δ₁ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu₀_le)]
        linarith
      have hFu₀_near : |F u₀ - F m_in| < gap / 4 := by
        simpa only [Real.dist_eq] using hF_near hdist_u₀
      have hFu₀_gt : liquidDropGroundState Vlim + 3 * gap / 4 < F u₀ := by
        have hFm : F m_in = liquidDropGroundState Vlim + gap := by
          dsimp only [F, gap]
          ring
        rw [hFm] at hFu₀_near
        linarith [(abs_lt.mp hFu₀_near).1]
      have hBin_tendsto : Tendsto (fun j ↦ volume.real (B j ∩ S t₀)) atTop (𝓝 u₀) :=
        hvol_K_tendsto (S t₀) (hg_cpt t₀)
      have hBout_tendsto :
          Tendsto (fun j ↦ volume.real (B j) - volume.real (B j ∩ S t₀)) atTop
            (𝓝 (Vlim - u₀)) :=
        (hVj_tendsto.congr fun j ↦ (hB_vreal j).symm).sub hBin_tendsto
      have hgs_sum_tendsto :
          Tendsto (fun j ↦ liquidDropGroundState (volume.real (B j ∩ S t₀)) +
              liquidDropGroundState (volume.real (B j) - volume.real (B j ∩ S t₀)))
            atTop (𝓝 (F u₀)) :=
        ((continuousAt_liquidDropGroundState_of_pos hu₀_pos).tendsto.comp hBin_tendsto).add
          ((continuousAt_liquidDropGroundState_of_pos hVu₀_pos).tendsto.comp hBout_tendsto)
      have hev_lhs : ∀ᶠ j in atTop,
          liquidDropGroundState Vlim + 5 * gap / 8 <
            liquidDropGroundState (volume.real (B j ∩ S t₀)) +
              liquidDropGroundState (volume.real (B j) - volume.real (B j ∩ S t₀)) :=
        hgs_sum_tendsto.eventually (Ioi_mem_nhds (by linarith))
      have hev_rhs : ∀ᶠ j in atTop,
          liquidDropEnergyReal (B j) < liquidDropGroundState Vlim + gap / 8 :=
        hEB_tendsto.eventually (Iio_mem_nhds (by linarith))
      have hev_G : ∀ᶠ j in atTop, ENNReal.ofReal (gap / 2) ≤ G j t₀ := by
        filter_upwards [hev_lhs, hev_rhs] with j hj1 hj2
        have hcut_j := hcut_t₀ j
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hlb_liminf : ENNReal.ofReal (gap / 2) ≤ liminf (fun j ↦ G j t₀) atTop :=
        (tendsto_const_nhds (x := ENNReal.ofReal (gap / 2))).liminf_eq.symm.trans_le
          (liminf_le_liminf hev_G)
      have hcontra_gap :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlb_liminf.trans hliminf_t₀)
      linarith
    · exact heq
  have hΩlim_vol_eq : volume Ωlim = ENNReal.ofReal Vlim := by
    rw [← hΩlim_vreal_eq, ofReal_measureReal hΩlim_fin]
  have hglobal_L1 : Tendsto (fun j ↦ volume (B j ∆ Ωlim)) atTop (𝓝 0) :=
    tendsto_symmDiff_of_local_and_volume_tendsto hB_fin hΩlim_meas hΩlim_fin
      (fun K hK ↦ hloc_conv K hK (subset_univ K))
      (by
        rw [hΩlim_vreal_eq]
        exact hVj_tendsto.congr fun j ↦ (hB_vreal j).symm)
  have hsd_real : Tendsto (fun j ↦ volume.real (B j ∆ Ωlim)) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hglobal_L1
    rw [ENNReal.toReal_zero] at h1
    exact h1.congr fun _ ↦ rfl
  have hcoul_tendsto :
      Tendsto (fun j ↦ coulombEnergyReal (B j)) atTop (𝓝 (coulombEnergyReal Ωlim)) := by
    let C := 2 * Real.pi * ballRadiusOfVolume (3 * Vlim) ^ 2
    have hC_lim : Tendsto (fun j ↦ C * volume.real (B j ∆ Ωlim)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsd_real.const_mul C
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hC_lim)
    rw [Real.dist_eq]
    have hvj : volume.real (B j) ≤ 2 * Vlim := by
      rw [hB_vreal j]
      exact (hVj_ub j).le
    have hR : ballRadiusOfVolume (volume.real (B j) + volume.real Ωlim) ≤
        ballRadiusOfVolume (3 * Vlim) := by
      rw [ballRadiusOfVolume_def, ballRadiusOfVolume_def]
      gcongr
      linarith [hΩlim_vreal_eq]
    refine (abs_coulombEnergyReal_sub_le (hB_meas (ψ j)).nullMeasurableSet (hB_fin j)
      hΩlim_meas.nullMeasurableSet hΩlim_fin).trans ?_
    dsimp only [C]
    have := ballRadiusOfVolume_nonneg (volume.real (B j) + volume.real Ωlim)
    gcongr
  have hper_real_tendsto :
      Tendsto (fun j ↦ (perimeter volume ⊤ (B j)).toReal) atTop
        (𝓝 (liquidDropGroundState Vlim - coulombEnergyReal Ωlim)) := by
    refine (hEB_tendsto.sub hcoul_tendsto).congr fun j ↦ ?_
    have hPfin : perimeter volume ⊤ (B j) ≠ ⊤ := fun htop ↦
      hB_Efin (ψ j) (by rw [liquidDropEnergy_def, htop, top_add])
    have hDfin : coulombEnergy (B j) ≠ ⊤ :=
      coulombEnergy_ne_top (hB_meas (ψ j)).nullMeasurableSet (hB_fin j)
    rw [liquidDropEnergyReal_eq_add hPfin hDfin, add_sub_cancel_right]
  have hper_enn_tendsto :
      Tendsto (fun j ↦ perimeter volume ⊤ (B j)) atTop
        (𝓝 (ENNReal.ofReal (liquidDropGroundState Vlim - coulombEnergyReal Ωlim))) := by
    refine (ENNReal.tendsto_ofReal hper_real_tendsto).congr fun j ↦ ?_
    have hPfin : perimeter volume ⊤ (B j) ≠ ⊤ := fun htop ↦
      hB_Efin (ψ j) (by rw [liquidDropEnergy_def, htop, top_add])
    exact ENNReal.ofReal_toReal hPfin
  have hP_Ωlim_le :
      perimeter volume ⊤ Ωlim ≤
        ENNReal.ofReal (liquidDropGroundState Vlim - coulombEnergyReal Ωlim) := by
    refine (perimeter_le_liminf
      (Eventually.of_forall fun j ↦ (hB_meas (ψ j)).nullMeasurableSet)
      hΩlim_meas.nullMeasurableSet fun K _ _ ↦ ?_).trans_eq hper_enn_tendsto.liminf_eq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal_L1
      (fun _ ↦ by positivity) fun _ ↦ measure_mono inter_subset_left
  have hP_Ωlim_fin : perimeter volume ⊤ Ωlim ≠ ⊤ :=
    (hP_Ωlim_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hD_Ωlim_fin : coulombEnergy Ωlim ≠ ⊤ :=
    coulombEnergy_ne_top hΩlim_meas.nullMeasurableSet hΩlim_fin
  have hE_Ωlim_fin : liquidDropEnergy Ωlim ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hP_Ωlim_fin, hD_Ωlim_fin⟩
  have hdiff_nn : 0 ≤ liquidDropGroundState Vlim - coulombEnergyReal Ωlim :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hper_real_tendsto
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hE_Ωlim_le : liquidDropEnergyReal Ωlim ≤ liquidDropGroundState Vlim := by
    have hPr : (perimeter volume ⊤ Ωlim).toReal ≤
        liquidDropGroundState Vlim - coulombEnergyReal Ωlim :=
      ENNReal.toReal_le_of_le_ofReal hdiff_nn hP_Ωlim_le
    rw [liquidDropEnergyReal_eq_add hP_Ωlim_fin hD_Ωlim_fin]
    linarith
  have hE_Ωlim_ge : liquidDropGroundState Vlim ≤ liquidDropEnergyReal Ωlim :=
    ENNReal.toReal_mono hE_Ωlim_fin
      (iInf_le_of_le Ωlim (iInf_le_of_le hΩlim_meas (iInf_le _ hΩlim_vol_eq)))
  have hmin_Ωlim : IsLiquidDropMinimizer Vlim Ωlim :=
    isLiquidDropMinimizer_iff_real.mpr
      ⟨hΩlim_meas, hΩlim_vol_eq, hE_Ωlim_fin, le_antisymm hE_Ωlim_le hE_Ωlim_ge⟩
  refine ⟨fun j ↦ ψ j + K₀, fun j ↦ yseq (ψ j), Ωlim, hφ_shift_mono, hmin_Ωlim, ?_⟩
  exact hglobal_L1.congr fun j ↦ by
    change volume (Bseq (ψ j) ∆ Ωlim) = volume (((yseq (ψ j) + ·) '' A₀ (ψ j)) ∆ Ωlim)
    rw [← hyseq (ψ j)]

end StrictBindingCompactness

/-! ### 3. Sub-Fission Minimizer Existence and Compactness Corollaries -/

section SubfissionExistenceAndCompactness

/-- **Sub-Fission Existence of Gamow Liquid-Drop Minimizers** (Frank–Nam 2021): for every volume
`0 < V ≤ ballFissionMass`, there exists a Borel-measurable subset `Ω ⊆ ℝ³` minimizing Gamow's
three-dimensional liquid-drop functional at volume `V`. -/
theorem exists_isLiquidDropMinimizer_of_le_ballFissionMass
    {V : ℝ} (hV₀ : 0 < V) (hV : V ≤ ballFissionMass) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsLiquidDropMinimizer V Ω := by
  rcases lt_or_eq_of_le (liquidDropGroundState_le_ballLiquidDropOfVolume V) with hlt_ball | heq_ball
  · have hbind : ∀ m ∈ Set.Ioo 0 V,
        liquidDropGroundState V <
          liquidDropGroundState m + liquidDropGroundState (V - m) := by
      rcases lt_or_eq_of_le hV with hlt_fis | rfl
      · exact fun m hm ↦ liquidDropGroundState_lt_add_of_lt_ballFissionMass hV₀ hlt_fis hm
      · exact fun m hm ↦ liquidDropGroundState_ballFissionMass_lt_add_of_lt_ball hlt_ball hm
    have hmin_seq (k : ℕ) : ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet A ∧ volume A = ENNReal.ofReal V ∧ liquidDropEnergy A ≠ ⊤ ∧
        liquidDropEnergyReal A ≤ liquidDropGroundState V + 1 / ((k : ℝ) + 1) := by
      let δ : ℝ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hlt_inf : liquidDropGroundStateENNReal V <
          liquidDropGroundStateENNReal V + ENNReal.ofReal δ :=
        ENNReal.lt_add_right (liquidDropGroundStateENNReal_ne_top V)
          (ENNReal.ofReal_pos.mpr hδ).ne'
      rw [liquidDropGroundStateENNReal_def] at hlt_inf
      obtain ⟨A, h1⟩ := iInf_lt_iff.mp hlt_inf
      obtain ⟨hA_meas, h2⟩ := iInf_lt_iff.mp h1
      obtain ⟨hA_vol, hEA_lt⟩ := iInf_lt_iff.mp h2
      have hrhs_fin : liquidDropGroundStateENNReal V + ENNReal.ofReal δ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨liquidDropGroundStateENNReal_ne_top V, ENNReal.ofReal_ne_top⟩
      have hEA_fin : liquidDropEnergy A ≠ ⊤ := (lt_trans hEA_lt hrhs_fin.lt_top).ne
      have hEA_real : liquidDropEnergyReal A ≤ liquidDropGroundState V + δ := by
        have hto := ENNReal.toReal_mono hrhs_fin hEA_lt.le
        rwa [ENNReal.toReal_add (liquidDropGroundStateENNReal_ne_top V) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hδ.le, ← liquidDropEnergyReal_def,
          ← liquidDropGroundState_def] at hto
      exact ⟨A, hA_meas, hA_vol, hEA_fin, hEA_real⟩
    choose Aseq hA_meas hA_vol hA_Efin hA_ub using hmin_seq
    have hE_tendsto :
        Tendsto (fun k ↦ liquidDropEnergyReal (Aseq k)) atTop
          (𝓝 (liquidDropGroundState V)) := by
      have hup : Tendsto (fun k : ℕ ↦ liquidDropGroundState V + 1 / ((k : ℝ) + 1)) atTop
          (𝓝 (liquidDropGroundState V)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := liquidDropGroundState V)).add
            tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k ↦ ?_) hA_ub
      exact ENNReal.toReal_mono (hA_Efin k)
        (iInf_le_of_le (Aseq k) (iInf_le_of_le (hA_meas k) (iInf_le _ (hA_vol k))))
    obtain ⟨_, _, Ωlim, _, hmin_Ωlim, _⟩ :=
      exists_subseq_translate_isLiquidDropMinimizer_of_strict_binding
        hV₀ hbind tendsto_const_nhds (fun _ ↦ hV₀) hA_meas hA_vol hA_Efin hE_tendsto
    exact ⟨Ωlim, hmin_Ωlim⟩
  · refine ⟨Metric.ball 0 (ballRadiusOfVolume V), isLiquidDropMinimizer_iff.mpr ?_⟩
    refine ⟨measurableSet_ball, volume_ball_ballRadiusOfVolume 0 V, ?_⟩
    rw [liquidDropEnergy_ball_ballRadiusOfVolume, ← ofReal_liquidDropGroundState, heq_ball]

/-- **Strict Sub-Fission `L¹(ℝ³)` Compactness Modulo Translations** (Frank–Lieb 2015): for every
`0 < Vlim < ballFissionMass`, every sequence `Vseq k > 0` converging to `Vlim`, and every sequence
of Gamow minimizers `Ωseq k` at volume `Vseq k`, there exist a strictly increasing subsequence `φ`,
translation vectors `x`, and a Gamow minimizer `Ωlim` at volume `Vlim` such that
`volume (((x k + ·) '' Ωseq (φ k)) ∆ Ωlim) → 0`. -/
theorem subfission_compactness_mod_translation
    {Vseq : ℕ → ℝ} {Vlim : ℝ} {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
    (hVlim₀ : 0 < Vlim) (hVlim : Vlim < ballFissionMass)
    (hTendsto : Tendsto Vseq atTop (𝓝 Vlim))
    (hVseq : ∀ k, 0 < Vseq k) (hMin : ∀ k, IsLiquidDropMinimizer (Vseq k) (Ωseq k)) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (Ωlim : Set (EuclideanSpace ℝ (Fin 3))),
      StrictMono φ ∧ IsLiquidDropMinimizer Vlim Ωlim ∧
        Tendsto (fun k ↦ volume (((x k + ·) '' Ωseq (φ k)) ∆ Ωlim)) atTop (𝓝 0) := by
  have hbind : ∀ m ∈ Set.Ioo 0 Vlim,
      liquidDropGroundState Vlim <
        liquidDropGroundState m + liquidDropGroundState (Vlim - m) :=
    fun m hm ↦ liquidDropGroundState_lt_add_of_lt_ballFissionMass hVlim₀ hVlim hm
  have hmeas (k : ℕ) : MeasurableSet (Ωseq k) := (isLiquidDropMinimizer_iff_real.mp (hMin k)).1
  have hvol (k : ℕ) : volume (Ωseq k) = ENNReal.ofReal (Vseq k) :=
    (isLiquidDropMinimizer_iff_real.mp (hMin k)).2.1
  have hEfin (k : ℕ) : liquidDropEnergy (Ωseq k) ≠ ⊤ :=
    (isLiquidDropMinimizer_iff_real.mp (hMin k)).2.2.1
  have hE_tendsto :
      Tendsto (fun k ↦ liquidDropEnergyReal (Ωseq k)) atTop
        (𝓝 (liquidDropGroundState Vlim)) := by
    refine ((continuousAt_liquidDropGroundState_of_pos hVlim₀).tendsto.comp hTendsto).congr
      fun k ↦ ?_
    exact ((isLiquidDropMinimizer_iff_real.mp (hMin k)).2.2.2).symm
  exact exists_subseq_translate_isLiquidDropMinimizer_of_strict_binding
    hVlim₀ hbind hTendsto hVseq hmeas hvol hEfin hE_tendsto

end SubfissionExistenceAndCompactness

end PaperLib.LiquidDrop
