module

public import PaperLib.Analysis.ODE.PeriodicStability.Sobolev

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Damped Hill Disconjugacy and Schur–Cohn Monodromy Bounds

This module proves strict positivity of the shifted damped Hill Dirichlet quadratic form,
`2π`-disconjugacy, and the Schur–Cohn monodromy bounds for damped Hill equations
`u''(t) + c u'(t) + q(t) u(t) = 0` with `0 < c` and `q ≤ m ∈ Ω_{k, c}`:

## Main declarations

- `ODE.integral_deriv_sq_add_gt_integral_mul_sq`: strict positivity of the shifted Dirichlet
  quadratic form on intervals of length at most `2π`.
- `ODE.dampedHillCompanion`: the `2 × 2` companion matrix `![![0, 1], ![-q t, -c]]`, with `_def`,
  `_apply`, `trace`, continuity, periodicity, and ODE solution APIs.
- `ODE.eq_zero_of_damped_hill_two_zeros`: `2π`-disconjugacy for all continuous `q ≤ m`.
- `ODE.norm_lt_one_of_charpoly_fin_two_schurCohn`: unit-disk eigenvalue confinement for `2 × 2`
  real matrices satisfying the Schur–Cohn inequalities.
- `ODE.schurCohn_monodromy_of_le_dampedTorres`: determinant contraction `M.det ∈ (0, 1)` and
  strict Schur–Cohn trace bounds `0 < 1 ± M.trace + M.det` for the monodromy matrix.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator Topology ContDiff

namespace ODE

section MatrixDerivHelpers

private lemma hasDerivAt_fin_two_matrix_iff {X : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {X' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j : Fin 2, HasDerivAt (fun s ↦ X s i j) (X' i j) t := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt t h
  · have hd : HasDerivAt (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, X s i j • Matrix.single i j (1 : ℝ))
        (∑ i : Fin 2, ∑ j : Fin 2, X' i j • Matrix.single i j (1 : ℝ)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (h i j).smul_const (Matrix.single i j (1 : ℝ))
    have h_id (M : Matrix (Fin 2) (Fin 2) ℝ) :
        ∑ i : Fin 2, ∑ j : Fin 2, M i j • Matrix.single i j (1 : ℝ) = M := by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
        (Matrix.matrix_eq_sum_single M).symm
    simpa only [h_id] using hd
end MatrixDerivHelpers

section QuadraticForm

/-- On `Icc t₁ t₂` (`t₁ < t₂`, `t₂ - t₁ ≤ 2π`), `2π`-periodicity of a continuous function `m`
bounds its `L^k(Ioo t₁ t₂)` norm by its `L^k(Ioo 0 (2 * π))` norm (`k ≥ 1`). -/
private lemma lpNorm_Ioo_le_of_periodic {m : ℝ → ℝ} (hm_cont : Continuous m)
    (hm_per : Function.Periodic m (2 * Real.pi)) (hm_pos : ∀ t, 0 ≤ m t)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hlen : t₂ - t₁ ≤ 2 * Real.pi) {k : ℝ≥0∞} (hk : 1 ≤ k) :
    (eLpNorm m k (Measure.restrict volume (Ioo t₁ t₂))).toReal ≤
      (eLpNorm m k (Measure.restrict volume (Ioo 0 (2 * Real.pi)))).toReal := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set μ₁ : Measure ℝ := Measure.restrict volume (Ioo t₁ t₂)
  set μ₂ : Measure ℝ := Measure.restrict volume (Ioo 0 (2 * Real.pi))
  have hm_mem1 : MemLp m k μ₁ :=
    hm_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self k
  have hm_mem2 : MemLp m k μ₂ :=
    hm_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self k
  by_cases htop : k = ⊤
  · subst htop
    let B : ℝ := lpNorm m ⊤ μ₂
    have hB_ae : ∀ᵐ s ∂μ₂, m s ≤ B := by
      filter_upwards [ae_le_lpNorm_exponent_top hm_mem2] with s hs
      rwa [Real.norm_of_nonneg (hm_pos s)] at hs
    have hIoo_le : ∀ x ∈ Ioo 0 (2 * Real.pi), m x ≤ B := by
      intro x hx
      by_contra hlt
      push Not at hlt
      let U : Set ℝ := Ioo 0 (2 * Real.pi) ∩ {s | B < m s}
      have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hm_cont)
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hlt⟩
      have h_null : μ₂ {s | B < m s} = 0 := by simpa [ae_iff, not_le] using hB_ae
      have h_eq : μ₂ {s | B < m s} = volume U := by
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hm_cont.measurable),
          inter_comm]
      rw [h_eq] at h_null
      exact hU_pos.ne' h_null
    have hm_le_B : ∀ s : ℝ, m s ≤ B := by
      intro s
      let x : ℝ := s - (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
      have hfl := Int.floor_le (s / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (s / (2 * Real.pi))
      rw [le_div_iff₀ h2pi] at hfl
      rw [div_lt_iff₀ h2pi] at hlt
      have hx_mem : x ∈ Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
      have hms_eq : m s = m x := by
        have hp := hm_per.int_mul (⌊s / (2 * Real.pi)⌋) x
        rw [show x + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = s by dsimp [x]; ring] at hp
        exact hp
      rw [hms_eq]
      have hsub : Icc 0 (2 * Real.pi) ⊆ closure (Ioo 0 (2 * Real.pi)) := by
        rw [closure_Ioo h2pi.ne]
      exact closure_minimal (fun z hz ↦ hIoo_le z hz) (isClosed_le hm_cont continuous_const)
        (hsub (Ico_subset_Icc_self hx_mem))
    rw [toReal_eLpNorm]
    have heLp : eLpNorm m ⊤ μ₁ ≤ ENNReal.ofReal B := by
      rw [eLpNorm_exponent_top hm_mem1.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (hm_pos s)]
      exact hm_le_B s
    have hB_nonneg : 0 ≤ B := lpNorm_nonneg
    calc lpNorm m ⊤ μ₁ = (eLpNorm m ⊤ μ₁).toReal := toReal_eLpNorm.symm
      _ ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
      _ = B := ENNReal.toReal_ofReal hB_nonneg
  · have hk_pos : 0 < k.toReal := by
      have h1 : (1 : ℝ) ≤ k.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono htop hk
      linarith
    have hk_ne_zero : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
    rw [toReal_eLpNorm, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hk_ne_zero htop hm_mem1.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hk_ne_zero htop hm_mem2.aestronglyMeasurable]
    refine Real.rpow_le_rpow
      (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (inv_nonneg.2 hk_pos.le)
    have h1 : (∫ s, ‖m s‖ ^ k.toReal ∂μ₁) = ∫ s in t₁..t₂, ‖m s‖ ^ k.toReal := by
      rw [intervalIntegral.integral_of_le ht₁₂.le, ← restrict_Ioo_eq_restrict_Ioc]
    have h2 : (∫ s, ‖m s‖ ^ k.toReal ∂μ₂) =
        ∫ s in (0 : ℝ)..(2 * Real.pi), ‖m s‖ ^ k.toReal := by
      rw [intervalIntegral.integral_of_le h2pi.le, ← restrict_Ioo_eq_restrict_Ioc]
    rw [h1, h2]
    let g : ℝ → ℝ := fun s ↦ ‖m s‖ ^ k.toReal
    have hg_cont : Continuous g :=
      (continuous_norm.comp hm_cont).rpow_const (fun _ ↦ Or.inr hk_pos.le)
    have hg_per : Function.Periodic g (2 * Real.pi) := fun s ↦ by
      dsimp [g]; rw [hm_per s]
    have hg_le : ∫ s in t₁..t₂, g s ≤ ∫ s in t₁..(t₁ + 2 * Real.pi), g s :=
      intervalIntegral.integral_mono_interval le_rfl ht₁₂.le (by linarith)
        ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
        (hg_cont.intervalIntegrable _ _)
    exact hg_le.trans_eq (hg_per.intervalIntegral_add_eq t₁ 0 |>.trans (by rw [zero_add]))

/-- **Strict positivity of the damped Hill Dirichlet quadratic form.** Let `0 < c`, `1 ≤ k`, and
`m : ℝ → ℝ` be continuous and `2π`-periodic with `∀ t, 0 < m t` and
`ODE.MemDampedTorresSet k c m`. Then for every `t₁ < t₂` with `t₂ - t₁ ≤ 2π` and every nontrivial
`v : ℝ → ℝ` `C¹` on `[t₁, t₂]` with `v t₁ = 0` and `v t₂ = 0`,
`∫ s in t₁..t₂, m s * (v s) ^ 2 <
  ∫ s in t₁..t₂, ((derivWithin v (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2)`. -/
theorem integral_deriv_sq_add_gt_integral_mul_sq {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m) {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ < t₂) (hlen : t₂ - t₁ ≤ 2 * Real.pi) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc t₁ t₂)) (hv1 : v t₁ = 0) (hv2 : v t₂ = 0)
    (hv_ne : ∃ t ∈ Icc t₁ t₂, v t ≠ 0) :
    ∫ s in t₁..t₂, m s * (v s) ^ 2 <
      ∫ s in t₁..t₂, ((derivWithin v (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) := by
  rcases hm_mem with ⟨hk, _, _, hm_lt⟩
  obtain ⟨hv_cont, hv'_cont, _⟩ := contDiffOn_Icc_derivWithin_props ht₁₂ hv
  set w := derivWithin v (Icc t₁ t₂)
  set D := ∫ s in t₁..t₂, (w s) ^ 2
  set V2 := ∫ s in t₁..t₂, (v s) ^ 2
  set E := ∫ s in t₁..t₂, ((w s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2)
  have hD_int : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume t₁ t₂ :=
    (hv'_cont.pow 2).intervalIntegrable_of_Icc ht₁₂.le
  have hV2_int : IntervalIntegrable (fun s ↦ (v s) ^ 2) volume t₁ t₂ :=
    (hv_cont.pow 2).intervalIntegrable_of_Icc ht₁₂.le
  have hE_eq : E = D + (c ^ 2 / 4) * V2 := by
    dsimp [E, D, V2]
    rw [intervalIntegral.integral_add hD_int (hV2_int.const_mul _),
      intervalIntegral.integral_const_mul]
  have hV2_pos : 0 < V2 := by
    obtain ⟨t₀, ht₀, hvt₀⟩ := hv_ne
    exact intervalIntegral.integral_pos ht₁₂ (hv_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      ⟨t₀, ht₀, sq_pos_of_ne_zero hvt₀⟩
  have hD_pos : 0 < D := by
    have hW := quarter_mul_integral_sq_le_integral_derivWithin_sq ht₁₂ hlen hv hv1 hv2
    linarith
  have hm_norm_le := lpNorm_Ioo_le_of_periodic hm_cont hm_per (fun t ↦ (hm_pos t).le) ht₁₂ hlen hk
  set μ₁ : Measure ℝ := Measure.restrict volume (Ioo t₁ t₂)
  have hm_mem1 : MemLp m k μ₁ :=
    hm_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self k
  have hm_norm_lt : lpNorm m k μ₁ < dampedTorresBound k c := by
    rw [← toReal_eLpNorm]
    exact hm_norm_le.trans_lt hm_lt
  by_cases htop : k = ⊤
  · subst htop
    rw [dampedTorresBound_top] at hm_norm_lt
    have h_ae : ∀ᵐ s ∂μ₁, m s ≤ lpNorm m ⊤ μ₁ := by
      filter_upwards [ae_le_lpNorm_exponent_top hm_mem1] with s hs
      rwa [Real.norm_of_nonneg (hm_pos s).le] at hs
    have hm_le_Icc : ∀ s ∈ Icc t₁ t₂, m s ≤ lpNorm m ⊤ μ₁ := by
      have h_ioo : ∀ s ∈ Ioo t₁ t₂, m s ≤ lpNorm m ⊤ μ₁ := fun s hs ↦ by
        by_contra hlt
        push Not at hlt
        let U : Set ℝ := Ioo t₁ t₂ ∩ {x | lpNorm m ⊤ μ₁ < m x}
        have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hm_cont)
        have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨s, hs, hlt⟩
        have h_null : μ₁ {x | lpNorm m ⊤ μ₁ < m x} = 0 := by simpa [ae_iff, not_le] using h_ae
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hm_cont.measurable),
          inter_comm] at h_null
        exact hU_pos.ne' h_null
      have hsub : Icc t₁ t₂ ⊆ closure (Ioo t₁ t₂) := by rw [closure_Ioo ht₁₂.ne]
      intro s hs
      exact closure_minimal (fun x hx ↦ h_ioo x hx) (isClosed_le hm_cont continuous_const)
        (hsub hs)
    have hint_le : ∫ s in t₁..t₂, m s * (v s) ^ 2 ≤ lpNorm m ⊤ μ₁ * V2 := by
      have h1 : IntervalIntegrable (fun s ↦ m s * (v s) ^ 2) volume t₁ t₂ :=
        ((hm_cont.continuousOn.mono (subset_univ _)).mul (hv_cont.pow 2)).intervalIntegrable_of_Icc
          ht₁₂.le
      have h2 := intervalIntegral.integral_mono_on ht₁₂.le h1 (hV2_int.const_mul _)
        fun s hs ↦ mul_le_mul_of_nonneg_right (hm_le_Icc s hs) (sq_nonneg _)
      rwa [intervalIntegral.integral_const_mul] at h2
    have h_strict : lpNorm m ⊤ μ₁ * V2 < ((1 + c ^ 2) / 4) * V2 :=
      mul_lt_mul_of_pos_right hm_norm_lt hV2_pos
    have hW := quarter_mul_integral_sq_le_integral_derivWithin_sq ht₁₂ hlen hv hv1 hv2
    have h_right : ((1 + c ^ 2) / 4) * V2 ≤ E := by
      rw [hE_eq, show ((1 + c ^ 2) / 4) * V2 = (1 / 4) * V2 + (c ^ 2 / 4) * V2 by ring]
      linarith
    exact hint_le.trans_lt (h_strict.trans_le h_right)
  · by_cases hk1 : k ≤ 1
    · have hk_eq : k = 1 := le_antisymm hk1 hk
      subst hk_eq
      rw [dampedTorresBound_one] at hm_norm_lt
      rw [lpNorm_one_eq_integral_norm hm_mem1.aestronglyMeasurable] at hm_norm_lt
      change ∫ x, ‖m x‖ ∂(Measure.restrict volume (Ioo t₁ t₂)) < max (2 / Real.pi) c at hm_norm_lt
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le ht₁₂.le] at hm_norm_lt
      have h_pos_int : ∫ s in t₁..t₂, m s = ∫ s in t₁..t₂, ‖m s‖ := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        exact (Real.norm_of_nonneg (hm_pos s).le).symm
      rw [← h_pos_int] at hm_norm_lt
      obtain ⟨sMax, hsMax_mem, hsMax⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht₁₂.le) (hv_cont.pow 2)
      have hvsMax_pos : 0 < (v sMax) ^ 2 := by
        obtain ⟨t₀, ht₀, hvt₀⟩ := hv_ne
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hvt₀) (hsMax ht₀)
      have hm_v_le : ∫ s in t₁..t₂, m s * (v s) ^ 2 ≤ (∫ s in t₁..t₂, m s) * (v sMax) ^ 2 := by
        have hi1 : IntervalIntegrable (fun s ↦ m s * (v s) ^ 2) volume t₁ t₂ :=
          ((hm_cont.continuousOn.mono (subset_univ _)).mul
            (hv_cont.pow 2)).intervalIntegrable_of_Icc ht₁₂.le
        have hi2 : IntervalIntegrable (fun s ↦ m s * (v sMax) ^ 2) volume t₁ t₂ :=
          (hm_cont.continuousOn.intervalIntegrable_of_Icc ht₁₂.le).mul_const _
        have hmono := intervalIntegral.integral_mono_on ht₁₂.le hi1 hi2 fun s hs ↦
          mul_le_mul_of_nonneg_left (hsMax hs) (hm_pos s).le
        rwa [intervalIntegral.integral_mul_const] at hmono
      rcases max_choice (2 / Real.pi) c with hmax | hmax
      · have h_sup := sq_le_pi_div_two_mul_integral_derivWithin_sq ht₁₂ hlen hv hv1 hv2 hsMax_mem
        have h_strict : (∫ s in t₁..t₂, m s) * (v sMax) ^ 2 < (2 / Real.pi) * (v sMax) ^ 2 :=
          mul_lt_mul_of_pos_right (hmax ▸ hm_norm_lt) hvsMax_pos
        have h_D_le_E : D ≤ E := by
          rw [hE_eq]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg ht₁₂.le fun _ _ ↦ sq_nonneg _))
        have h_2pi : (2 / Real.pi) * (v sMax) ^ 2 ≤ D := by
          have h1 := mul_le_mul_of_nonneg_left h_sup (by positivity : 0 ≤ 2 / Real.pi)
          rwa [show (2 / Real.pi) * ((Real.pi / 2) * D) = D by
            field_simp [Real.pi_ne_zero]] at h1
        exact hm_v_le.trans_lt (h_strict.trans_le (h_2pi.trans h_D_le_E))
      · have h_sup := mul_sq_le_integral_derivWithin_sq_add_sq hc ht₁₂ hv hv1 hv2 hsMax_mem
        have h_strict : (∫ s in t₁..t₂, m s) * (v sMax) ^ 2 < c * (v sMax) ^ 2 :=
          mul_lt_mul_of_pos_right (hmax ▸ hm_norm_lt) hvsMax_pos
        exact hm_v_le.trans_lt (h_strict.trans_le h_sup)
    · have hk1' : 1 < k := not_le.1 hk1
      rw [dampedTorresBound_def, ite_eq_right (fun h ↦ (htop h).elim),
        ite_eq_right (fun h ↦ (hk1 h).elim), torresConjugateExp_of_one_lt_ne_top hk1' htop]
        at hm_norm_lt
      have hk_real_gt : 1 < k.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hk1'
      have hk_sub : 0 < k.toReal - 1 := sub_pos.2 hk_real_gt
      set r : ℝ := 2 * k.toReal / (k.toReal - 1)
      have hr2 : 2 < r := by dsimp [r]; rw [lt_div_iff₀ hk_sub]; linarith
      have hr1 : 1 ≤ r := by linarith
      set p' : ℝ := k.toReal / (k.toReal - 1)
      have hp'_eq : p' = r / 2 := by dsimp [p', r]; ring
      have h_conj : k.toReal.HolderConjugate p' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hk_real_gt, ?_⟩
        dsimp [p']
        field_simp [hk_sub.ne']
        ring
      have hv2_mem : MemLp (fun s ↦ (v s) ^ 2) (ENNReal.ofReal p') μ₁ :=
        (hv_cont.pow 2).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self (ENNReal.ofReal p')
      have hm_mem_real : MemLp m (ENNReal.ofReal k.toReal) μ₁ := by
        simpa only [ENNReal.ofReal_toReal htop] using hm_mem1
      have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg h_conj
        (Eventually.of_forall fun s ↦ (hm_pos s).le)
        (Eventually.of_forall fun s ↦ sq_nonneg (v s))
        hm_mem_real hv2_mem
      have h_lhs_eq : ∫ s, m s * (v s) ^ 2 ∂μ₁ = ∫ s in t₁..t₂, m s * (v s) ^ 2 := by
        rw [intervalIntegral.integral_of_le ht₁₂.le, ← restrict_Ioo_eq_restrict_Ioc]
      have hm_lp_eq : (∫ s, m s ^ k.toReal ∂μ₁) ^ (1 / k.toReal) = lpNorm m k μ₁ := by
        rw [lpNorm_eq_integral_norm_rpow_toReal (zero_lt_one.trans hk1').ne' htop
          hm_mem1.aestronglyMeasurable, one_div]
        congr 1
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (hm_pos s).le]
      have hv2_lp_eq : (∫ s, ((v s) ^ 2) ^ p' ∂μ₁) ^ (1 / p') =
          (∫ s in t₁..t₂, |v s| ^ r) ^ (2 / r) := by
        have hpow_congr : (∫ s, ((v s) ^ 2) ^ p' ∂μ₁) = ∫ s in t₁..t₂, |v s| ^ r := by
          rw [intervalIntegral.integral_of_le ht₁₂.le, ← restrict_Ioo_eq_restrict_Ioc]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [← sq_abs (v s), ← Real.rpow_natCast (|v s|) 2,
            ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, hp'_eq]
          congr 1
          ring
        rw [hpow_congr, hp'_eq, one_div_div]
      rw [h_lhs_eq, hm_lp_eq, hv2_lp_eq] at h_holder
      have hJ_pos : 0 < ∫ s in t₁..t₂, |v s| ^ r := by
        obtain ⟨t₀, ht₀, hvt₀⟩ := hv_ne
        exact intervalIntegral.integral_pos ht₁₂
          ((continuous_abs.comp_continuousOn hv_cont).rpow_const (fun _ _ ↦ Or.inr (by linarith)))
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
          ⟨t₀, ht₀, Real.rpow_pos_of_pos (abs_pos.2 hvt₀) r⟩
      have hJr_pos : 0 < (∫ s in t₁..t₂, |v s| ^ r) ^ (2 / r) := Real.rpow_pos_of_pos hJ_pos _
      have h_strict : lpNorm m k μ₁ * (∫ s in t₁..t₂, |v s| ^ r) ^ (2 / r) <
          torresSobolevConst (ENNReal.ofReal r) * (∫ s in t₁..t₂, |v s| ^ r) ^ (2 / r) :=
        mul_lt_mul_of_pos_right hm_norm_lt hJr_pos
      have h_sobolev := torresSobolevConst_mul_rpow_integral_le ht₁₂ hlen hr1 hv hv1 hv2
      have h_D_le_E : D ≤ E := by
        rw [hE_eq]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) hV2_pos.le)
      exact h_holder.trans_lt (h_strict.trans_le (h_sobolev.trans h_D_le_E))

end QuadraticForm

section DisconjugacyAndSchurCohn

/-- Companion matrix `Matrix.of ![![0, 1], ![-q t, -c]]` for `u'' + c u' + q u = 0`. -/
def dampedHillCompanion (q : ℝ → ℝ) (c t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1], ![-q t, -c]]

/-- Unfolded formula for `ODE.dampedHillCompanion`. -/
theorem dampedHillCompanion_def (q : ℝ → ℝ) (c t : ℝ) :
    dampedHillCompanion q c t = Matrix.of ![![(0 : ℝ), 1], ![-q t, -c]] := rfl

@[simp, grind =]
theorem dampedHillCompanion_apply (q : ℝ → ℝ) (c t : ℝ) (i j : Fin 2) :
    dampedHillCompanion q c t i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -q t else -c) := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem trace_dampedHillCompanion (q : ℝ → ℝ) (c t : ℝ) :
    (dampedHillCompanion q c t).trace = -c := by
  simp [Matrix.trace_fin_two]

lemma continuous_dampedHillCompanion {q : ℝ → ℝ} (hq : Continuous q) (c : ℝ) :
    Continuous (fun t ↦ dampedHillCompanion q c t) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [dampedHillCompanion_apply]
  · exact continuous_const
  · exact continuous_const
  · exact hq.neg
  · exact continuous_const

lemma periodic_dampedHillCompanion {q : ℝ → ℝ} {T : ℝ} (hq : Function.Periodic q T) (c : ℝ) :
    Function.Periodic (fun t ↦ dampedHillCompanion q c t) T := fun t ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hq t]

lemma dampedHill_eq_of_two_mulVec {q : ℝ → ℝ} (hq : Continuous q) (c : ℝ)
    {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (-c * u' t - q t * u t) t) :
    ∀ t, (fun s ↦ ![u s, u' s]) t =
      TauCeti.dysonSeriesLeft (fun s ↦ dampedHillCompanion q c s) t *ᵥ ![u 0, u' 0] := by
  refine TauCeti.eq_dysonSeriesLeft_mulVec (continuous_dampedHillCompanion hq c) fun t ↦ ?_
  have hx : HasDerivAt (fun s ↦ ![u s, u' s]) ![u' t, -c * u' t - q t * u t] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact hu t
    · exact hu' t
  refine hx.congr_deriv ?_
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma hasDerivAt_dampedHill_mulVec {q : ℝ → ℝ} (hq : Continuous q) (c : ℝ)
    (x₀ : Fin 2 → ℝ) (t : ℝ) :
    let X : ℝ → Fin 2 → ℝ :=
      fun s ↦ TauCeti.dysonSeriesLeft (fun τ ↦ dampedHillCompanion q c τ) s *ᵥ x₀
    HasDerivAt (fun s ↦ X s 0) (X t 1) t ∧
      HasDerivAt (fun s ↦ X s 1) (-c * X t 1 - q t * X t 0) t := by
  intro X
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (continuous_dampedHillCompanion hq c) x₀ t
  have hc := hasDerivAt_pi.1 hd
  refine ⟨(hc 0).congr_deriv ?_, (hc 1).congr_deriv ?_⟩
  · dsimp only [X]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dampedHillCompanion_def]
  · dsimp only [X]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dampedHillCompanion_def]
    ring

/-- **Damped Hill disconjugacy on intervals of length at most `2π`.** Let `0 < c`, `1 ≤ k`, and
`m : ℝ → ℝ` be continuous and `2π`-periodic with `∀ t, 0 < m t` and `ODE.MemDampedTorresSet k c m`.
If `q : ℝ → ℝ` is continuous with `∀ t, q t ≤ m t`, and `(u, u')` solves
`u' = u'`, `(u')' = -c u' - q u` globally with `u t₁ = 0` and `u t₂ = 0` for `t₁ < t₂ ≤ t₁ + 2π`,
then `u t = 0` for all `t : ℝ`. -/
theorem eq_zero_of_damped_hill_two_zeros {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m q u u' : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m)
    (hq_cont : Continuous q) (hqm : ∀ t, q t ≤ m t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (-c * u' t - q t * u t) t)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hlen : t₂ - t₁ ≤ 2 * Real.pi)
    (hu1 : u t₁ = 0) (hu2 : u t₂ = 0) :
    ∀ t : ℝ, u t = 0 := by
  let v : ℝ → ℝ := fun t ↦ Real.exp (c / 2 * t) * u t
  have hv_deriv : ∀ t, HasDerivAt v
      (Real.exp (c / 2 * t) * (u' t + (c / 2) * u t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (c / 2 * s)) ((c / 2) * Real.exp (c / 2 * t)) t :=
      (((hasDerivAt_id' t).const_mul (c / 2)).exp).congr_deriv (by ring)
    refine (hexp.mul (hu t)).congr_deriv ?_; ring
  have hv'_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp (c / 2 * s) * (u' s + (c / 2) * u s))
      (-(q t - c ^ 2 / 4) * v t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (c / 2 * s)) ((c / 2) * Real.exp (c / 2 * t)) t :=
      (((hasDerivAt_id' t).const_mul (c / 2)).exp).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s ↦ u' s + (c / 2) * u s)
        ((-c * u' t - q t * u t) + (c / 2) * u' t) t :=
      (hu' t).add ((hu t).const_mul (c / 2))
    refine (hexp.mul hlin).congr_deriv ?_; dsimp [v]; ring
  have hv_c2 : ContDiff ℝ 1 v := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, ?_⟩
    rw [show deriv v = fun t ↦ Real.exp (c / 2 * t) * (u' t + (c / 2) * u t) from
      funext fun t ↦ (hv_deriv t).deriv]
    have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu t).continuousAt
    have hu'_cont : Continuous u' := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hu'_cont.add (continuous_const.mul hu_cont))
  have hv1 : v t₁ = 0 := by simp [v, hu1]
  have hv2 : v t₂ = 0 := by simp [v, hu2]
  have hv_zero_Icc : ∀ t ∈ Icc t₁ t₂, v t = 0 := by
    by_contra hnot
    push Not at hnot
    have h_strict := integral_deriv_sq_add_gt_integral_mul_sq hc hm_cont hm_per hm_pos hm_mem
      ht₁₂ hlen hv_c2.contDiffOn hv1 hv2 hnot
    let w : ℝ → ℝ := fun s ↦ Real.exp (c / 2 * s) * (u' s + (c / 2) * u s)
    have hw_eq : ∀ s ∈ Ioo t₁ t₂, derivWithin v (Icc t₁ t₂) s = w s := fun s hs ↦ by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), (hv_deriv s).deriv]
    have h_ibp : ∫ s in t₁..t₂, ((derivWithin v (Icc t₁ t₂) s) ^ 2 +
        (c ^ 2 / 4 - q s) * (v s) ^ 2) = 0 := by
      have hvw_deriv : ∀ s ∈ Icc t₁ t₂,
          HasDerivAt (fun x ↦ v x * w x)
            (w s ^ 2 + (c ^ 2 / 4 - q s) * v s ^ 2) s := fun s _ ↦ by
        refine ((hv_deriv s).mul (hv'_deriv s)).congr_deriv ?_; dsimp [w]; ring
      have hv_cont : Continuous v := hv_c2.continuous
      have hw_cont : Continuous w :=
        continuous_iff_continuousAt.2 fun s ↦ (hv'_deriv s).continuousAt
      have hint_vw : IntervalIntegrable (fun s ↦ w s ^ 2 + (c ^ 2 / 4 - q s) * v s ^ 2)
          volume t₁ t₂ :=
        ((hw_cont.pow 2).add ((continuous_const.sub hq_cont).mul
          (hv_cont.pow 2))).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hvw_deriv s (by rwa [uIcc_of_le ht₁₂.le] at hs)) hint_vw
      rw [hv1, hv2, zero_mul, zero_mul, sub_zero] at hftc
      rw [← hftc, intervalIntegral.integral_of_le ht₁₂.le, intervalIntegral.integral_of_le ht₁₂.le,
        ← restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hw_eq s hs]
    have h_le_q : ∫ s in t₁..t₂, ((derivWithin v (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) ≤
        ∫ s in t₁..t₂, m s * (v s) ^ 2 := by
      obtain ⟨_, hv'_cont, _⟩ := contDiffOn_Icc_derivWithin_props ht₁₂ hv_c2.contDiffOn
      have hi1 : IntervalIntegrable
          (fun s ↦ (derivWithin v (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) volume t₁ t₂ :=
        ((hv'_cont.pow 2).add (continuousOn_const.mul (hv_c2.continuous.continuousOn.pow 2))
          ).intervalIntegrable_of_Icc ht₁₂.le
      have hi2 : IntervalIntegrable (fun s ↦ m s * (v s) ^ 2) volume t₁ t₂ :=
        ((hm_cont.mul (hv_c2.continuous.pow 2)).intervalIntegrable _ _)
      have hi3 : IntervalIntegrable
          (fun s ↦ (derivWithin v (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4 - q s) * (v s) ^ 2)
          volume t₁ t₂ :=
        ((hv'_cont.pow 2).add
          ((continuousOn_const.sub hq_cont.continuousOn).mul
            (hv_c2.continuous.continuousOn.pow 2))).intervalIntegrable_of_Icc ht₁₂.le
      have hi4 : IntervalIntegrable (fun s ↦ (q s - m s) * (v s) ^ 2) volume t₁ t₂ :=
        ((hq_cont.sub hm_cont).mul (hv_c2.continuous.pow 2)).intervalIntegrable _ _
      have hdiff : (∫ s in t₁..t₂,
          ((derivWithin v (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2)) -
          ∫ s in t₁..t₂, m s * (v s) ^ 2 =
          (∫ s in t₁..t₂,
            ((derivWithin v (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4 - q s) * (v s) ^ 2)) +
          ∫ s in t₁..t₂, (q s - m s) * (v s) ^ 2 := by
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_add hi3 hi4]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hqm_nonpos : ∫ s in t₁..t₂, (q s - m s) * (v s) ^ 2 ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg ht₁₂.le fun s _ ↦ ?_
        have h1 : 0 ≤ m s - q s := sub_nonneg.2 (hqm s)
        nlinarith [sq_nonneg (v s)]
      linarith
    linarith
  have hu_zero_Icc : ∀ t ∈ Icc t₁ t₂, u t = 0 := fun t ht ↦ by
    have h1 := hv_zero_Icc t ht
    dsimp [v] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_ne_zero _)
  have hu'_t₁ : u' t₁ = 0 := by
    have hd_within : HasDerivWithinAt u (u' t₁) (Icc t₁ t₂) t₁ := (hu t₁).hasDerivWithinAt
    have hd_zero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc t₁ t₂) t₁ :=
      hasDerivWithinAt_const t₁ (Icc t₁ t₂) 0
    have hd_within0 : HasDerivWithinAt u 0 (Icc t₁ t₂) t₁ :=
      hd_zero.congr (fun s hs ↦ hu_zero_Icc s hs) (hu_zero_Icc t₁ (left_mem_Icc.2 ht₁₂.le))
    have hud : UniqueDiffWithinAt ℝ (Icc t₁ t₂) t₁ :=
      uniqueDiffOn_Icc ht₁₂ t₁ (left_mem_Icc.2 ht₁₂.le)
    exact (hd_within.derivWithin hud).symm.trans (hd_within0.derivWithin hud)
  have hsol := dampedHill_eq_of_two_mulVec hq_cont c hu hu'
  have h0_at_t1 : ![u t₁, u' t₁] = 0 := by
    ext i; fin_cases i <;> simp [hu1, hu'_t₁]
  have h_init0 : ![u 0, u' 0] = 0 := by
    have ht1 := hsol t₁
    dsimp only at ht1
    rw [h0_at_t1] at ht1
    have hunit := TauCeti.isUnit_dysonSeriesLeft (continuous_dampedHillCompanion hq_cont c) t₁
    obtain ⟨M_inv, hinv⟩ := hunit.exists_left_inv
    have hmul := congrArg (fun z ↦ M_inv *ᵥ z) ht1
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
    exact hmul.symm
  intro t
  have ht := hsol t
  dsimp only at ht
  rw [h_init0, Matrix.mulVec_zero] at ht
  have h0 := congrFun ht 0
  simpa using h0

/-- **Schur–Cohn unit-disk root criterion for `2 × 2` real matrices.** If
`M : Matrix (Fin 2) (Fin 2) ℝ` satisfies `M.det < 1`, `0 < 1 + M.trace + M.det`, and
`0 < 1 - M.trace + M.det`, then every complex root `μ : ℂ` of `M.charpoly` (equivalently every
complex eigenvalue of `M`) satisfies `‖μ‖ < 1`. -/
theorem norm_lt_one_of_charpoly_fin_two_schurCohn {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det < 1) (hplus : 0 < 1 + M.trace + M.det) (hminus : 0 < 1 - M.trace + M.det)
    {μ : ℂ} (hroot : Polynomial.IsRoot (M.charpoly.map (algebraMap ℝ ℂ)) μ) :
    ‖μ‖ < 1 := by
  have hchar := Matrix.charpoly_fin_two M
  rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_map, Polynomial.eval₂_add,
    Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X] at hroot
  have h_poly : μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 := by simpa using hroot
  by_cases him : μ.im = 0
  · have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him
    rw [hμ_eq] at h_poly
    have hre : μ.re ^ 2 - M.trace * μ.re + M.det = 0 := by
      have h := congrArg Complex.re h_poly
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_add] using h
    have h_abs_tr : |M.trace| < 1 + M.det := abs_lt.2 ⟨by linarith, by linarith⟩
    have h_tr_lt_2 : |M.trace| < 2 := by linarith
    by_contra hnorm
    push Not at hnorm
    rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    rcases le_abs.1 hnorm with hge | hle
    · have h_quad : (μ.re - 1) * (μ.re + (1 - M.trace)) = -(1 - M.trace + M.det) := by
        linear_combination hre
      have h_pos1 : 0 ≤ μ.re - 1 := sub_nonneg.2 hge
      have h_pos2 : 0 < μ.re + (1 - M.trace) := by linarith [(abs_lt.1 h_tr_lt_2).2]
      have h_mul_nonneg : 0 ≤ (μ.re - 1) * (μ.re + (1 - M.trace)) :=
        mul_nonneg h_pos1 h_pos2.le
      linarith
    · have h_le_neg1 : μ.re ≤ -1 := by linarith
      have h_quad : (μ.re + 1) * (μ.re - (1 + M.trace)) = -(1 + M.trace + M.det) := by
        linear_combination hre
      have h_nonpos1 : μ.re + 1 ≤ 0 := by linarith
      have h_neg2 : μ.re - (1 + M.trace) < 0 := by linarith [(abs_lt.1 h_tr_lt_2).1]
      have h_mul_nonneg : 0 ≤ (μ.re + 1) * (μ.re - (1 + M.trace)) :=
        mul_nonneg_of_nonpos_of_nonpos h_nonpos1 h_neg2.le
      linarith
  · have him_poly := congrArg Complex.im h_poly
    simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him_poly
    have h_re_eq : μ.re = M.trace / 2 := by
      have h1 : μ.im * (2 * μ.re - M.trace) = 0 := by linarith
      have h2 : 2 * μ.re - M.trace = 0 := (mul_eq_zero.1 h1).resolve_left him
      linarith
    have hre_poly := congrArg Complex.re h_poly
    simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre_poly
    have h_norm_sq : ‖μ‖ ^ 2 = M.det := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      rw [h_re_eq] at hre_poly ⊢
      linarith
    have h_sq_lt : ‖μ‖ ^ 2 < 1 := h_norm_sq.trans_lt hdet
    nlinarith [norm_nonneg μ]

/-- **Schur–Cohn monodromy bounds for damped Hill equations.** Let `0 < c`, `1 ≤ k`,
`m : ℝ → ℝ` be continuous and `2π`-periodic with `∀ t, 0 < m t` and
`ODE.MemDampedTorresSet k c m`, and let `q : ℝ → ℝ` be continuous and `2π`-periodic with
`∀ t, q t ≤ m t`. Setting
`M := TauCeti.monodromyOp (fun t ↦ Matrix.of ![![(0 : ℝ), 1], ![-q t, -c]]) (2 * π) 0`:
1) `M.det = Real.exp (-2 * π * c) ∈ Ioo 0 1`;
2) `0 < 1 + M.trace + M.det` unconditionally;
3) if additionally `∀ t, 0 ≤ q t` and `ODE.IsPosPeriodicAE (2 * π) q`, then
   `0 < 1 - M.trace + M.det` (and hence `|M.trace| < 1 + M.det`). -/
theorem schurCohn_monodromy_of_le_dampedTorres {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m q : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q (2 * Real.pi)) (hqm : ∀ t, q t ≤ m t) :
    let M := TauCeti.monodromyOp
      (fun t ↦ Matrix.of ![![(0 : ℝ), 1], ![-q t, -c]]) (2 * Real.pi) 0
    M.det ∈ Ioo 0 1 ∧ 0 < 1 + M.trace + M.det ∧
      ((∀ t, 0 ≤ q t) → IsPosPeriodicAE (2 * Real.pi) q → 0 < 1 - M.trace + M.det) := by
  intro M
  have hA_cont : Continuous (fun t ↦ dampedHillCompanion q c t) :=
    continuous_dampedHillCompanion hq_cont c
  have hM_eq : M = TauCeti.dysonSeriesLeft (fun t ↦ dampedHillCompanion q c t) (2 * Real.pi) := by
    simp [M, TauCeti.monodromyOp_zero_right, dampedHillCompanion_def]
  have hdet_eq : M.det = Real.exp (-2 * Real.pi * c) := by
    rw [hM_eq, TauCeti.det_dysonSeriesLeft_matrix hA_cont (2 * Real.pi)]
    simp only [trace_dampedHillCompanion, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    congr 1; ring
  have hdet_Ioo : M.det ∈ Ioo 0 1 := by
    rw [hdet_eq]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos, hc])⟩
  have h_homotopy : ∀ s ∈ Icc (0 : ℝ) 1,
      let M_s := TauCeti.dysonSeriesLeft (fun t ↦ dampedHillCompanion (fun τ ↦ s * q τ) c t)
        (2 * Real.pi)
      0 < (1 + M_s).det := by
    let F : ℝ → ℝ := fun s ↦
      (1 + TauCeti.dysonSeriesLeft (fun t ↦ dampedHillCompanion (fun τ ↦ s * q τ) c t)
        (2 * Real.pi)).det
    have hF_cont : Continuous F := by
      have hA_un : Continuous (Function.uncurry
          fun (s : ℝ) (t : ℝ) ↦ dampedHillCompanion (fun τ ↦ s * q τ) c t) := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp only
        · exact continuous_const
        · exact continuous_const
        · exact (continuous_fst.mul (hq_cont.comp continuous_snd)).neg
        · exact continuous_const
      have hd_cont : Continuous (fun s : ℝ ↦ TauCeti.dysonSeriesLeft
          (fun t ↦ dampedHillCompanion (fun τ ↦ s * q τ) c t) (2 * Real.pi)) :=
        (TauCeti.continuous_parametric_dysonSeriesLeft hA_un).comp
          (continuous_id.prodMk continuous_const)
      exact (continuous_const.add hd_cont).matrix_det
    have hF0 : 0 < F 0 := by
      have hA0 : (fun t ↦ dampedHillCompanion (fun τ ↦ (0 : ℝ) * q τ) c t) =
          fun _ ↦ dampedHillCompanion (fun _ ↦ 0) c 0 := by
        ext t i j; fin_cases i <;> fin_cases j <;> simp
      let U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
        Matrix.of ![![(1 : ℝ), (1 - Real.exp (-c * t)) / c], ![0, Real.exp (-c * t)]]
      have hU_deriv : ∀ t, HasDerivAt U (dampedHillCompanion (fun _ ↦ 0) c 0 * U t) t := by
        intro t
        have h_exp : HasDerivAt (fun s ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t :=
          (((hasDerivAt_id' t).const_mul (-c)).exp).congr_deriv (by ring)
        have h_off : HasDerivAt (fun s ↦ (1 - Real.exp (-c * s)) / c) (Real.exp (-c * t)) t := by
          refine (((hasDerivAt_const t (1 : ℝ)).sub h_exp).div_const c).congr_deriv ?_
          field_simp [hc.ne']; ring
        rw [hasDerivAt_fin_two_matrix_iff]; intro i j; fin_cases i <;> fin_cases j
        · simpa [U, Matrix.mul_apply, Fin.sum_univ_two, dampedHillCompanion_def] using
            hasDerivAt_const t (1 : ℝ)
        · simpa [U, Matrix.mul_apply, Fin.sum_univ_two, dampedHillCompanion_def] using h_off
        · simpa [U, Matrix.mul_apply, Fin.sum_univ_two, dampedHillCompanion_def] using
            hasDerivAt_const t (0 : ℝ)
        · simpa [U, Matrix.mul_apply, Fin.sum_univ_two, dampedHillCompanion_def] using h_exp
      have hU0 : U 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [U]
      have hU_eq : TauCeti.dysonSeriesLeft (fun _ ↦ dampedHillCompanion (fun _ ↦ 0) c 0)
          (2 * Real.pi) = U (2 * Real.pi) := by
        have h := TauCeti.eq_dysonSeriesLeft_mul continuous_const hU_deriv (2 * Real.pi)
        rw [hU0, Matrix.mul_one] at h; exact h.symm
      dsimp only [F]; rw [hA0, hU_eq, Matrix.det_one_add_fin_two]
      have htrU : (U (2 * Real.pi)).trace = 1 + Real.exp (-c * (2 * Real.pi)) := by
        simp [U, Matrix.trace_fin_two]
      have hdetU : (U (2 * Real.pi)).det = Real.exp (-c * (2 * Real.pi)) := by
        simp [U, Matrix.det_fin_two]
      rw [htrU, hdetU]; positivity
    have hF_ne : ∀ s ∈ Icc (0 : ℝ) 1, F s ≠ 0 := by
      intro s hs hFs0
      obtain ⟨x₀, hx₀_ne, hx₀_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hFs0
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg] at hx₀_eig
      have hx₀_eig' : TauCeti.dysonSeriesLeft
          (fun t ↦ dampedHillCompanion (fun τ ↦ s * q τ) c t) (2 * Real.pi) *ᵥ x₀ = -x₀ :=
        neg_eq_iff_eq_neg.1 hx₀_eig.symm
      let q_s : ℝ → ℝ := fun τ ↦ s * q τ
      have hqs_cont : Continuous q_s := continuous_const.mul hq_cont
      have hqs_per : Function.Periodic q_s (2 * Real.pi) := fun τ ↦ by dsimp [q_s]; rw [hq_per τ]
      have hqs_le : ∀ τ, q_s τ ≤ m τ := fun τ ↦ by
        dsimp [q_s]
        rcases le_or_gt (q τ) 0 with hqn | hqp
        · exact (mul_nonpos_of_nonneg_of_nonpos hs.1 hqn).trans (hm_pos τ).le
        · exact (mul_le_of_le_one_left hqp.le hs.2).trans (hqm τ)
      let X : ℝ → Fin 2 → ℝ :=
        fun t ↦ TauCeti.dysonSeriesLeft (fun τ ↦ dampedHillCompanion q_s c τ) t *ᵥ x₀
      have hX_anti : ∀ t, X (t + 2 * Real.pi) = -X t := fun t ↦ by
        dsimp only [X]
        rw [TauCeti.dysonSeriesLeft_add_of_periodic (continuous_dampedHillCompanion hqs_cont c)
          (periodic_dampedHillCompanion hqs_per c) t, ← Matrix.mulVec_mulVec, hx₀_eig',
          Matrix.mulVec_neg]
      let u : ℝ → ℝ := fun t ↦ X t 0
      let u' : ℝ → ℝ := fun t ↦ X t 1
      have h_ode := fun t ↦ hasDerivAt_dampedHill_mulVec hqs_cont c x₀ t
      have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (h_ode t).1.continuousAt
      have hu_anti : u (2 * Real.pi) = -u 0 := by simpa [u] using congrFun (hX_anti 0) 0
      have h_zero : ∃ t₁ ∈ Icc (0 : ℝ) (2 * Real.pi), u t₁ = 0 := by
        rcases le_or_gt 0 (u 0) with hu0_ge | hu0_lt
        · exact intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hu_cont.continuousOn
            ⟨by linarith [hu_anti], hu0_ge⟩
        · exact intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hu_cont.continuousOn
            ⟨hu0_lt.le, by linarith [hu_anti]⟩
      obtain ⟨t₁, _, hut₁⟩ := h_zero
      have hut₂ : u (t₁ + 2 * Real.pi) = 0 := by
        have h1 : u (t₁ + 2 * Real.pi) = -u t₁ := congrFun (hX_anti t₁) 0
        rw [h1, hut₁, neg_zero]
      have hu_all_zero := eq_zero_of_damped_hill_two_zeros hc hm_cont hm_per hm_pos hm_mem
        hqs_cont hqs_le (fun t ↦ (h_ode t).1) (fun t ↦ (h_ode t).2)
        (by linarith [Real.pi_pos] : t₁ < t₁ + 2 * Real.pi) (by ring_nf; rfl) hut₁ hut₂
      have hu'_0 : u' 0 = 0 := by
        have hd0 := (h_ode 0).1
        have hd_const : HasDerivAt u 0 0 := (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall hu_all_zero)
        exact hd0.unique hd_const
      have hx₀_eq0 : x₀ = 0 := by
        have hu0 : u 0 = 0 := hu_all_zero 0
        have hx_eq : X 0 = x₀ := by simp [X, TauCeti.dysonSeriesLeft_zero]
        ext i; fin_cases i
        · simpa [u, hx_eq] using hu0
        · simpa [u', hx_eq] using hu'_0
      exact hx₀_ne hx₀_eq0
    intro s hs
    change 0 < F s
    by_contra hle
    have hle' : F s ≤ 0 := not_lt.1 hle
    obtain ⟨z, hz_mem, hFz⟩ := intermediate_value_Icc' hs.1 (hF_cont.continuousOn.mono
      (Icc_subset_Icc_right hs.2)) ⟨hle', hF0.le⟩
    exact hF_ne z ⟨hz_mem.1, hz_mem.2.trans hs.2⟩ hFz
  have hplus : 0 < 1 + M.trace + M.det := by
    have h1 := h_homotopy 1 ⟨zero_le_one, le_rfl⟩
    dsimp only at h1
    rw [Matrix.det_one_add_fin_two] at h1
    simpa [hM_eq, one_mul] using h1
  refine ⟨hdet_Ioo, hplus, fun hq_nonneg hq_pos_ae ↦ ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨t_min, _, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h2pi.le) hm_cont.continuousOn
  set δ : ℝ := m t_min
  have hδ_pos : 0 < δ := hm_pos t_min
  have hδ_le : ∀ t, δ ≤ m t := fun t ↦ by
    let x : ℝ := t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
    have hfl := Int.floor_le (t / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at hfl
    rw [div_lt_iff₀ h2pi] at hlt
    have hm_eq : m t = m x := by
      have hp := hm_per.int_mul (⌊t / (2 * Real.pi)⌋) x
      rw [show x + (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = t by dsimp [x]; ring] at hp
      exact hp
    rw [hm_eq]; exact ht_min ⟨by linarith, by linarith⟩
  set α : ℝ := min δ (c ^ 2 / 8)
  have hα_pos : 0 < α := lt_min hδ_pos (by positivity)
  have hα_le_m : ∀ t, α ≤ m t := fun t ↦ (min_le_left _ _).trans (hδ_le t)
  have h_homotopy_minus : ∀ s ∈ Icc (0 : ℝ) 1,
      let q_s : ℝ → ℝ := fun τ ↦ (1 - s) * q τ + s * α
      let M_s := TauCeti.dysonSeriesLeft (fun t ↦ dampedHillCompanion q_s c t) (2 * Real.pi)
      0 < (1 - M_s).det := by
    let F : ℝ → ℝ := fun s ↦
      (1 - TauCeti.dysonSeriesLeft
        (fun t ↦ dampedHillCompanion (fun τ ↦ (1 - s) * q τ + s * α) c t) (2 * Real.pi)).det
    have hF_cont : Continuous F := by
      have hA_un : Continuous (Function.uncurry
          fun (s : ℝ) (t : ℝ) ↦ dampedHillCompanion (fun τ ↦ (1 - s) * q τ + s * α) c t) := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp only
        · exact continuous_const
        · exact continuous_const
        · exact (((continuous_const.sub continuous_fst).mul
            (hq_cont.comp continuous_snd)).add (continuous_fst.mul continuous_const)).neg
        · exact continuous_const
      have hd_cont : Continuous (fun s : ℝ ↦ TauCeti.dysonSeriesLeft
          (fun t ↦ dampedHillCompanion (fun τ ↦ (1 - s) * q τ + s * α) c t) (2 * Real.pi)) :=
        (TauCeti.continuous_parametric_dysonSeriesLeft hA_un).comp
          (continuous_id.prodMk continuous_const)
      exact (continuous_const.sub hd_cont).matrix_det
    have hF1 : 0 < F 1 := by
      have hq1 : (fun t ↦ dampedHillCompanion (fun τ ↦ (1 - (1 : ℝ)) * q τ + 1 * α) c t) =
          fun _ ↦ dampedHillCompanion (fun _ ↦ α) c 0 := by
        ext t i j; fin_cases i <;> fin_cases j <;> simp
      have h_disc_pos : 0 < c ^ 2 - 4 * α := by nlinarith [min_le_right δ (c ^ 2 / 8)]
      set γ : ℝ := Real.sqrt (c ^ 2 - 4 * α)
      have hγ_pos : 0 < γ := Real.sqrt_pos.2 h_disc_pos
      have hγ_sq : γ ^ 2 = c ^ 2 - 4 * α := Real.sq_sqrt h_disc_pos.le
      set r₁ : ℝ := (-c + γ) / 2
      set r₂ : ℝ := (-c - γ) / 2
      have hr₁_eq : r₁ ^ 2 + c * r₁ + α = 0 := by dsimp [r₁]; linear_combination hγ_sq / 4
      have hr₂_eq : r₂ ^ 2 + c * r₂ + α = 0 := by dsimp [r₂]; linear_combination hγ_sq / 4
      have hr₁_neg : r₁ < 0 := by
        have hlt : γ < c := by nlinarith [hγ_pos, hc, hγ_sq, hα_pos]
        dsimp [r₁]; linarith
      have hr₂_neg : r₂ < 0 := by dsimp [r₂]; linarith
      have hr_diff : r₁ - r₂ = γ := by dsimp [r₁, r₂]; ring
      let Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
        (r₁ - r₂)⁻¹ • Matrix.of
          ![![r₁ * Real.exp (r₂ * t) - r₂ * Real.exp (r₁ * t),
              Real.exp (r₁ * t) - Real.exp (r₂ * t)],
            ![r₁ * r₂ * (Real.exp (r₂ * t) - Real.exp (r₁ * t)),
              r₁ * Real.exp (r₁ * t) - r₂ * Real.exp (r₂ * t)]]
      have hZ0 : Z 0 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Z, hr_diff, hγ_pos.ne']
      have hZ_deriv : ∀ t, HasDerivAt Z (dampedHillCompanion (fun _ ↦ α) c 0 * Z t) t := by
        intro t
        have he1 : HasDerivAt (fun s ↦ Real.exp (r₁ * s)) (r₁ * Real.exp (r₁ * t)) t :=
          (((hasDerivAt_id' t).const_mul r₁).exp).congr_deriv (by ring)
        have he2 : HasDerivAt (fun s ↦ Real.exp (r₂ * s)) (r₂ * Real.exp (r₂ * t)) t :=
          (((hasDerivAt_id' t).const_mul r₂).exp).congr_deriv (by ring)
        have hne_diff : r₁ - r₂ ≠ 0 := hr_diff.symm ▸ hγ_pos.ne'
        rw [hasDerivAt_fin_two_matrix_iff]; intro i j
        fin_cases i <;> fin_cases j
        · refine (((he2.const_mul r₁).sub (he1.const_mul r₂)).const_smul (r₁ - r₂)⁻¹).congr_deriv ?_
          simp only [Z, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
            dampedHillCompanion_def, smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        · refine ((he1.sub he2).const_smul (r₁ - r₂)⁻¹).congr_deriv ?_
          simp only [Z, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
            dampedHillCompanion_def, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        · refine (((he2.sub he1).const_mul (r₁ * r₂)).const_smul (r₁ - r₂)⁻¹).congr_deriv ?_
          simp only [Z, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
            dampedHillCompanion_def, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsum : r₁ + r₂ = -c := by dsimp [r₁, r₂]; ring
          have hprod : r₁ * r₂ = α := by dsimp [r₁, r₂]; linear_combination -hγ_sq / 4
          rw [← hprod, ← neg_eq_iff_eq_neg.2 hsum]; ring
        · refine (((he1.const_mul r₁).sub (he2.const_mul r₂)).const_smul (r₁ - r₂)⁻¹).congr_deriv ?_
          simp only [Z, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
            dampedHillCompanion_def, smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination ((r₁ - r₂)⁻¹ * Real.exp (r₁ * t)) * hr₁_eq -
            ((r₁ - r₂)⁻¹ * Real.exp (r₂ * t)) * hr₂_eq
      have hZ_eq : TauCeti.dysonSeriesLeft (fun _ ↦ dampedHillCompanion (fun _ ↦ α) c 0)
          (2 * Real.pi) = Z (2 * Real.pi) := by
        have h := TauCeti.eq_dysonSeriesLeft_mul continuous_const hZ_deriv (2 * Real.pi)
        rw [hZ0, Matrix.mul_one] at h; exact h.symm
      dsimp only [F]; rw [hq1, hZ_eq, Matrix.det_one_sub_fin_two]
      have htrZ : (Z (2 * Real.pi)).trace =
          Real.exp (r₁ * (2 * Real.pi)) + Real.exp (r₂ * (2 * Real.pi)) := by
        simp only [Z, Matrix.trace_fin_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [show r₁ - r₂ ≠ 0 from hr_diff.symm ▸ hγ_pos.ne']; ring
      have hdetZ : (Z (2 * Real.pi)).det =
          Real.exp (r₁ * (2 * Real.pi)) * Real.exp (r₂ * (2 * Real.pi)) := by
        rw [← hZ_eq, TauCeti.det_dysonSeriesLeft_matrix continuous_const (2 * Real.pi),
          ← Real.exp_add]
        simp only [trace_dampedHillCompanion, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero]
        congr 1; dsimp [r₁, r₂]; ring
      rw [htrZ, hdetZ, show 1 - (Real.exp (r₁ * (2 * Real.pi)) + Real.exp (r₂ * (2 * Real.pi))) +
          Real.exp (r₁ * (2 * Real.pi)) * Real.exp (r₂ * (2 * Real.pi)) =
          (1 - Real.exp (r₁ * (2 * Real.pi))) * (1 - Real.exp (r₂ * (2 * Real.pi))) by ring]
      exact mul_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hr₁_neg h2pi)))
        (sub_pos.2 (Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hr₂_neg h2pi)))
    have hF_ne : ∀ s ∈ Icc (0 : ℝ) 1, F s ≠ 0 := by
      intro s hs hFs0
      obtain ⟨x₀, hx₀_ne, hx₀_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hFs0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm] at hx₀_eig
      let q_s : ℝ → ℝ := fun τ ↦ (1 - s) * q τ + s * α
      have hqs_cont : Continuous q_s := (continuous_const.mul hq_cont).add continuous_const
      have hqs_per : Function.Periodic q_s (2 * Real.pi) := fun τ ↦ by dsimp [q_s]; rw [hq_per τ]
      have hqs_nonneg : ∀ τ, 0 ≤ q_s τ := fun τ ↦
        add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (hq_nonneg τ)) (mul_nonneg hs.1 hα_pos.le)
      have hqs_le : ∀ τ, q_s τ ≤ m τ := fun τ ↦ by
        dsimp [q_s]
        have h1 : (1 - s) * q τ ≤ (1 - s) * m τ :=
          mul_le_mul_of_nonneg_left (hqm τ) (sub_nonneg.2 hs.2)
        have h2 : s * α ≤ s * m τ := mul_le_mul_of_nonneg_left (hα_le_m τ) hs.1
        linarith
      let X : ℝ → Fin 2 → ℝ :=
        fun t ↦ TauCeti.dysonSeriesLeft (fun τ ↦ dampedHillCompanion q_s c τ) t *ᵥ x₀
      have hX_per : Function.Periodic X (2 * Real.pi) := fun t ↦ by
        dsimp only [X]
        rw [TauCeti.dysonSeriesLeft_add_of_periodic (continuous_dampedHillCompanion hqs_cont c)
          (periodic_dampedHillCompanion hqs_per c) t, ← Matrix.mulVec_mulVec, hx₀_eig]
      let u : ℝ → ℝ := fun t ↦ X t 0
      let u' : ℝ → ℝ := fun t ↦ X t 1
      have h_ode := fun t ↦ hasDerivAt_dampedHill_mulVec hqs_cont c x₀ t
      have hu_per : Function.Periodic u (2 * Real.pi) := fun t ↦ congrFun (hX_per t) 0
      have hu'_per : Function.Periodic u' (2 * Real.pi) := fun t ↦ congrFun (hX_per t) 1
      have hu_ne_zero : ∃ t, u t ≠ 0 := by
        by_contra h_all0; push Not at h_all0
        have hu'_0 : u' 0 = 0 := by
          have hd0 := (h_ode 0).1
          exact hd0.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall h_all0))
        have hx₀_eq0 : x₀ = 0 := by
          have hx_eq : X 0 = x₀ := by simp [X, TauCeti.dysonSeriesLeft_zero]
          ext i; fin_cases i
          · simpa [u, hx_eq] using h_all0 0
          · simpa [u', hx_eq] using hu'_0
        exact hx₀_ne hx₀_eq0
      have hu_never_zero : ∀ t, u t ≠ 0 := fun t₁ hut₁ ↦ by
        have hut₂ : u (t₁ + 2 * Real.pi) = 0 := by rw [hu_per t₁, hut₁]
        have h0 := eq_zero_of_damped_hill_two_zeros hc hm_cont hm_per hm_pos hm_mem
          hqs_cont hqs_le (fun t ↦ (h_ode t).1) (fun t ↦ (h_ode t).2)
          (by linarith : t₁ < t₁ + 2 * Real.pi) (by ring_nf; rfl) hut₁ hut₂
        obtain ⟨t₂, ht₂⟩ := hu_ne_zero
        exact ht₂ (h0 t₂)
      have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (h_ode t).1.continuousAt
      have h_sign : (∀ t, 0 < u t) ∨ (∀ t, u t < 0) := by
        rcases lt_or_gt_of_ne (hu_never_zero 0) with hu0_lt | hu0_gt
        · right; intro t
          rcases lt_or_gt_of_ne (hu_never_zero t) with ht_lt | ht_gt
          · exact ht_lt
          · exfalso
            rcases le_total t 0 with ht0 | ht0
            · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc' ht0 hu_cont.continuousOn
                ⟨hu0_lt.le, ht_gt.le⟩
              exact hu_never_zero z hz0
            · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc ht0 hu_cont.continuousOn
                ⟨hu0_lt.le, ht_gt.le⟩
              exact hu_never_zero z hz0
        · left; intro t
          rcases lt_or_gt_of_ne (hu_never_zero t) with ht_lt | ht_gt
          · exfalso
            rcases le_total t 0 with ht0 | ht0
            · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc ht0 hu_cont.continuousOn
                ⟨ht_lt.le, hu0_gt.le⟩
              exact hu_never_zero z hz0
            · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc' ht0 hu_cont.continuousOn
                ⟨ht_lt.le, hu0_gt.le⟩
              exact hu_never_zero z hz0
          · exact ht_gt
      have h_int_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), q_s t * u t = 0 := by
        have hu'_int :
            IntervalIntegrable (fun t ↦ -c * u' t - q_s t * u t) volume 0 (2 * Real.pi) :=
          ((continuous_const.mul
            (continuous_iff_continuousAt.2 fun t ↦ (h_ode t).2.continuousAt)).sub
              (hqs_cont.mul hu_cont)).intervalIntegrable _ _
        have hftc1 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (h_ode t).2) hu'_int
        have hu'2pi : u' (2 * Real.pi) = u' 0 := by simpa using hu'_per 0
        have hu_int : IntervalIntegrable u' volume 0 (2 * Real.pi) :=
          (continuous_iff_continuousAt.2 fun t ↦ (h_ode t).2.continuousAt).intervalIntegrable _ _
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (h_ode t).1) hu_int
        have hu2pi : u (2 * Real.pi) = u 0 := by simpa using hu_per 0
        have hqu_int : IntervalIntegrable (fun t ↦ q_s t * u t) volume 0 (2 * Real.pi) :=
          (hqs_cont.mul hu_cont).intervalIntegrable _ _
        have h_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), (-c * u' t - q_s t * u t) =
            (-c) * (∫ t in (0 : ℝ)..(2 * Real.pi), u' t) -
              ∫ t in (0 : ℝ)..(2 * Real.pi), q_s t * u t := by
          rw [intervalIntegral.integral_sub (hu_int.const_mul _) hqu_int,
            intervalIntegral.integral_const_mul]
        have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), (-c * u' t - q_s t * u t) = 0 := by
          change ∫ t in (0 : ℝ)..(2 * Real.pi), (-c * u' t - q_s t * u t) =
            u' (2 * Real.pi) - u' 0 at hftc1
          linarith [hftc1, hu'2pi]
        have h2 : ∫ t in (0 : ℝ)..(2 * Real.pi), u' t = 0 := by
          change ∫ t in (0 : ℝ)..(2 * Real.pi), u' t = u (2 * Real.pi) - u 0 at hftc2
          linarith [hftc2, hu2pi]
        rw [h1, h2, mul_zero, zero_sub] at h_eq
        linarith
      have hqs_pos_pt : ∃ t₀ ∈ Ioo 0 (2 * Real.pi), 0 < q_s t₀ := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · obtain ⟨t₀, ht₀, hqt₀⟩ := hq_pos_ae.exists_mem_Ioo_pos
          exact ⟨t₀, ht₀, by simpa [q_s] using hqt₀⟩
        · refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_⟩
          have h1 : 0 ≤ (1 - s) * q Real.pi := mul_nonneg (sub_nonneg.2 hs.2) (hq_nonneg Real.pi)
          have h2 : 0 < s * α := mul_pos hs_pos hα_pos
          linarith
      obtain ⟨t₀, ht₀, hqt₀⟩ := hqs_pos_pt
      rcases h_sign with hpos | hneg
      · have h_pos_int : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), q_s t * u t :=
          intervalIntegral.integral_pos h2pi (hqs_cont.mul hu_cont).continuousOn
            (fun t _ ↦ mul_nonneg (hqs_nonneg t) (hpos t).le)
            ⟨t₀, Ioo_subset_Icc_self ht₀, mul_pos hqt₀ (hpos t₀)⟩
        linarith
      · have h_neg_int : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), -(q_s t * u t) :=
          intervalIntegral.integral_pos h2pi (hqs_cont.mul hu_cont).neg.continuousOn
            (fun t _ ↦ by nlinarith [hqs_nonneg t, hneg t])
            ⟨t₀, Ioo_subset_Icc_self ht₀, by nlinarith [hqt₀, hneg t₀]⟩
        rw [intervalIntegral.integral_neg, h_int_zero, neg_zero] at h_neg_int
        exact lt_irrefl 0 h_neg_int
    intro s hs
    change 0 < F s
    by_contra hle
    obtain ⟨z, hz_mem, hFz⟩ := intermediate_value_Icc hs.2 (hF_cont.continuousOn.mono
      (Icc_subset_Icc_left hs.1)) ⟨not_lt.1 hle, hF1.le⟩
    exact hF_ne z ⟨hs.1.trans hz_mem.1, hz_mem.2⟩ hFz
  have h0 := h_homotopy_minus 0 ⟨le_rfl, zero_le_one⟩
  dsimp only at h0
  have h0_eq : (fun t ↦ dampedHillCompanion (fun τ ↦ (1 - (0 : ℝ)) * q τ + 0 * α) c t) =
      fun t ↦ dampedHillCompanion q c t := by ext t i j; fin_cases i <;> fin_cases j <;> simp
  rw [h0_eq, ← hM_eq, Matrix.det_one_sub_fin_two] at h0; exact h0
end DisconjugacyAndSchurCohn
end ODE
