module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.BesselTransition
public import PaperLib.Probability.BrownianExcursion.Defs
public import PaperLib.Probability.BrownianMotion.BrownianExcursion.LevyHitDensity
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Chi.Gaussian

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Brownian Excursion Skeleton Joint Density

This module establishes the exact multi-interval survival probability and joint Lebesgue density
(`excursionSkeletonDensity`) of finite-dimensional evaluations and interval minima of the standard
unit-duration Brownian excursion (`stdBrownianExcursionMeasure`), all under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma bessel3NormMap_eq_norm_toLp (w : Fin 3 → C(unitInterval, ℝ)) (u : unitInterval) :
    bessel3NormMap w u = ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i u)‖ := by
  rw [bessel3NormMap_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma prod_sqrt_two_pi_mul_heatGaussDensity {s : ℝ} (hs : 0 < s) (y : Fin 3 → ℝ)
    (hy : 0 < ‖WithLp.toLp 2 y‖) :
    ∏ i : Fin 3, (Real.sqrt (2 * Real.pi) * heatGaussDensity s (y i)) =
      (Real.sqrt (2 * Real.pi) / ‖WithLp.toLp 2 y‖) * levyHitDensity ‖WithLp.toLp 2 y‖ s := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm_sq : ‖WithLp.toLp 2 y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [Fin.prod_univ_three, levyHitDensity_of_pos _ hs]
  simp only [heatGaussDensity_of_pos hs]
  let c : ℝ := Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi * s))
  have hcoef : c * c * c = Real.sqrt (2 * Real.pi) / ‖WithLp.toLp 2 y‖ *
      (‖WithLp.toLp 2 y‖ / Real.sqrt (2 * Real.pi * s ^ 3)) := by
    dsimp only [c]; rw [Real.sqrt_mul h2pi.le s, Real.sqrt_mul h2pi.le (s ^ 3)]
    have hcube : Real.sqrt (s ^ 3) = Real.sqrt s * Real.sqrt s * Real.sqrt s := by
      rw [pow_succ, pow_two, Real.sqrt_mul (mul_nonneg hs.le hs.le), Real.sqrt_mul hs.le]
    rw [hcube]; field_simp [Real.sqrt_ne_zero'.mpr h2pi, Real.sqrt_ne_zero'.mpr hs, hy.ne']
  have hexp : Real.exp (-(y 0) ^ 2 / (2 * s)) * Real.exp (-(y 1) ^ 2 / (2 * s)) *
      Real.exp (-(y 2) ^ 2 / (2 * s)) = Real.exp (-‖WithLp.toLp 2 y‖ ^ 2 / (2 * s)) := by
    rw [← Real.exp_add, ← Real.exp_add, hnorm_sq]; congr 1; ring
  have hre : (Real.sqrt (2 * Real.pi) *
        (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-(y 0) ^ 2 / (2 * s)))) *
      (Real.sqrt (2 * Real.pi) *
        (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-(y 1) ^ 2 / (2 * s)))) *
      (Real.sqrt (2 * Real.pi) *
        (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-(y 2) ^ 2 / (2 * s)))) =
      (c * c * c) * (Real.exp (-(y 0) ^ 2 / (2 * s)) * Real.exp (-(y 1) ^ 2 / (2 * s)) *
        Real.exp (-(y 2) ^ 2 / (2 * s))) := by dsimp only [c]; ring
  rw [hre, hcoef, hexp]; ring

private lemma lintegral_wiener3PathLaw_eval_and_intervalMin_gt :
    ∀ (m : ℕ) (u : Fin (m + 1) → ℝ≥0) (_hu0 : 0 < u 0) (_hu_strict : StrictMono u)
      (A : Fin (m + 1) → Set ℝ) (_hA : ∀ j, MeasurableSet (A j)) (_hApos : ∀ j, A j ⊆ Set.Ioi 0)
      (r : Fin m → ℝ) (_hr : ∀ j, 0 < r j) (F : ℝ → ℝ≥0∞) (_hF : Measurable F),
      let τ : Fin (m + 1) → unitInterval := fun j ↦
        ⟨(u j : ℝ) / (u (Fin.last m) : ℝ),
          ⟨div_nonneg (u j).coe_nonneg (u (Fin.last m)).coe_nonneg,
           (div_le_one (NNReal.coe_pos.mpr (lt_of_lt_of_le _hu0
             (_hu_strict.monotone (Fin.zero_le _))))).mpr
             (NNReal.coe_le_coe.mpr (_hu_strict.monotone (Fin.le_last j)))⟩⟩
      ∫⁻ w in {w : Fin 3 → C(unitInterval, ℝ) |
          (∀ j : Fin (m + 1), bessel3NormMap w (τ j) ∈ A j) ∧
          (∀ j : Fin m, r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))},
        F (bessel3NormMap w 1) ∂(wiener3PathLaw (u (Fin.last m))) =
      ∫⁻ a : Fin (m + 1) → ℝ,
        ({a : Fin (m + 1) → ℝ | (∀ j, a j ∈ A j) ∧
            (∀ j : Fin m, r j < a j.castSucc ∧ r j < a j.succ)}).indicator
          (fun a ↦ ENNReal.ofReal (2 * a (Fin.last m) * levyHitDensity (a 0) (u 0) *
            ∏ j : Fin m,
              (heatGaussDensity ((u j.succ : ℝ) - (u j.castSucc : ℝ)) (a j.succ - a j.castSucc) -
               heatGaussDensity ((u j.succ : ℝ) - (u j.castSucc : ℝ))
                 (a j.castSucc + a j.succ - 2 * r j))) * F (a (Fin.last m))) a
  | 0, u, hu0, hu_strict, A, hA, hApos, _r, _hr, F, hF => by
      intro τ
      have hτ0 : τ 0 = 1 := by ext; exact div_self (NNReal.coe_pos.mpr hu0).ne'
      have hEv : {w : Fin 3 → C(unitInterval, ℝ) |
            (∀ j : Fin 1, bessel3NormMap w (τ j) ∈ A j) ∧
            (∀ j : Fin 0, _r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))} =
          (fun w ↦ bessel3NormMap w 1) ⁻¹' A 0 := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_one,
          IsEmpty.forall_iff, and_true, hτ0]
      have hm_ev1 : Measurable (fun w : Fin 3 → C(unitInterval, ℝ) ↦ bessel3NormMap w 1) :=
        (ContinuousMap.measurable_eval 1).comp continuous_bessel3NormMap.measurable
      have hlaw : (wiener3PathLaw (u 0)).map (fun w ↦ bessel3NormMap w 1) =
          chiMeasure 3 (Real.sqrt (u 0 : ℝ)) := by
        have hcomp : (fun w : Fin 3 → C(unitInterval, ℝ) ↦ bessel3NormMap w 1) =
            (fun y : Fin 3 → ℝ ↦ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖) ∘
              (fun w i ↦ w i 1) := funext fun w ↦ bessel3NormMap_eq_norm_toLp w 1
        have hm_pi : Measurable (fun (w : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ w i 1) :=
          measurable_pi_iff.mpr fun i ↦
            (ContinuousMap.measurable_eval 1).comp (measurable_pi_apply i)
        have hm_n : Measurable (fun y : Fin 3 →
          ℝ ↦ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖) :=
          continuous_norm.measurable.comp (WithLp.measurable_toLp 2 _)
        rw [hcomp, ← Measure.map_map hm_n hm_pi, map_eval_one_wiener3PathLaw hu0,
          TauCeti.Probability.map_norm_pi_gaussianReal hu0.ne']
        simp [Fintype.card_fin]
      rw [hEv, ← lintegral_indicator ((hA 0).preimage hm_ev1)]
      have hLHS : ∫⁻ w, ((fun w ↦ bessel3NormMap w 1) ⁻¹' A 0).indicator
            (fun w ↦ F (bessel3NormMap w 1)) w ∂(wiener3PathLaw (u (Fin.last 0))) =
          ∫⁻ b, (A 0).indicator F b ∂((wiener3PathLaw (u 0)).map (fun w ↦ bessel3NormMap w 1)) := by
        rw [Fin.last_zero, lintegral_map (hF.indicator (hA 0)) hm_ev1]
        refine lintegral_congr fun w ↦ ?_
        by_cases h : bessel3NormMap w 1 ∈ A 0
        · rw [Set.indicator_of_mem (show w ∈ (fun w ↦ bessel3NormMap w 1) ⁻¹' A 0 from h),
            Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (show w ∉ (fun w ↦ bessel3NormMap w 1) ⁻¹' A 0 from h),
            Set.indicator_of_notMem h]
      rw [hLHS, hlaw, chiMeasure_eq_withDensity (by norm_num),
        lintegral_withDensity_eq_lintegral_mul volume (measurable_chiPDF _ _) (hF.indicator (hA 0))]
      have hvol := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
      have hvol_eq := hvol.lintegral_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
        (fun a : Fin 1 → ℝ ↦
          ({a : Fin 1 → ℝ | (∀ j, a j ∈ A j) ∧
              (∀ j : Fin 0, _r j < a j.castSucc ∧ _r j < a j.succ)}).indicator
            (fun a ↦ ENNReal.ofReal (2 * a (Fin.last 0) * levyHitDensity (a 0) (u 0) *
              ∏ j : Fin 0,
                (heatGaussDensity ((u j.succ : ℝ) - (u j.castSucc : ℝ)) (a j.succ - a j.castSucc) -
                 heatGaussDensity ((u j.succ : ℝ) - (u j.castSucc : ℝ))
                   (a j.castSucc + a j.succ - 2 * _r j))) * F (a (Fin.last 0))) a)
      refine (lintegral_congr fun b ↦ ?_).trans hvol_eq
      simp only [MeasurableEquiv.funUnique_symm_apply, Fin.prod_univ_zero, mul_one,
        IsEmpty.forall_iff, and_true, Pi.mul_apply]
      by_cases hb : b ∈ A 0
      · have hb_pos : 0 < b := hApos 0 hb
        rw [Set.indicator_of_mem hb,
          Set.indicator_of_mem (show uniqueElim b ∈ {a : Fin 1 → ℝ | ∀ j, a j ∈ A j} from
            Fin.forall_fin_one.mpr hb),
          chiPDF_eq_ofReal, chiPDFReal_three_sqrt (NNReal.coe_pos.mpr hu0) hb_pos]
        simp [uniqueElim]
      · rw [Set.indicator_of_notMem hb, mul_zero,
          Set.indicator_of_notMem (show uniqueElim b ∉ {a : Fin 1 → ℝ | ∀ j, a j ∈ A j} from
            fun h ↦ hb (h 0))]
  | m + 1, u, hu0, hu_strict, A, hA, hApos, r, hr, F, hF => by
      dsimp only
      let t₁ : ℝ≥0 := u (Fin.last m).castSucc
      let t₂ : ℝ≥0 := u (Fin.last (m + 1)) - t₁
      have ht₁ : 0 < t₁ := lt_of_lt_of_le hu0 (hu_strict.monotone (Fin.zero_le _))
      have ht_lt : t₁ < u (Fin.last (m + 1)) := hu_strict (by simp [Fin.lt_def])
      have ht₂ : 0 < t₂ := tsub_pos_of_lt ht_lt
      have ht12 : t₁ + t₂ = u (Fin.last (m + 1)) := add_tsub_cancel_of_le ht_lt.le
      have hp0 : 0 < (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) :=
        div_pos (NNReal.coe_pos.mpr ht₁) (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))
      have hp1 : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) < 1 :=
        (div_lt_one (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))).mpr
          (lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht₂))
      have htot_pos : (0 : ℝ) < (u (Fin.last (m + 1)) : ℝ) :=
        NNReal.coe_pos.mpr (ht₁.trans ht_lt)
      have hp_val : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) = (t₁ : ℝ) / (u (Fin.last (m + 1)) : ℝ) := by
        rw [← NNReal.coe_add, ht12]
      let τ : Fin (m + 2) → unitInterval := fun j ↦
        ⟨(u j : ℝ) / (u (Fin.last (m + 1)) : ℝ),
          ⟨div_nonneg (u j).coe_nonneg (u (Fin.last (m + 1))).coe_nonneg,
           (div_le_one htot_pos).mpr (NNReal.coe_le_coe.mpr (hu_strict.monotone (Fin.le_last j)))⟩⟩
      let u' : Fin (m + 1) → ℝ≥0 := fun j ↦ u j.castSucc
      have hu'0 : 0 < u' 0 := hu0
      have hu'_strict : StrictMono u' :=
        fun i j hij ↦ hu_strict (Fin.castSucc_lt_castSucc_iff.mpr hij)
      let τ' : Fin (m + 1) → unitInterval := fun j ↦
        ⟨(u' j : ℝ) / (u' (Fin.last m) : ℝ),
          ⟨div_nonneg (u' j).coe_nonneg (u' (Fin.last m)).coe_nonneg,
           (div_le_one (NNReal.coe_pos.mpr ht₁)).mpr
             (NNReal.coe_le_coe.mpr (hu'_strict.monotone (Fin.le_last j)))⟩⟩
      have hEv_m : MeasurableSet {w : Fin 3 → C(unitInterval, ℝ) |
          (∀ j : Fin (m + 2), bessel3NormMap w (τ j) ∈ A j) ∧
          (∀ j : Fin (m +
            1), r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))} := by
        have hEq : {w : Fin 3 → C(unitInterval, ℝ) |
              (∀ j : Fin (m + 2), bessel3NormMap w (τ j) ∈ A j) ∧
              (∀ j : Fin (m +
                1), r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))} =
            (⋂ j : Fin (m + 2), (fun w ↦ bessel3NormMap w (τ j)) ⁻¹' A j) ∩
            (⋂ j : Fin (m +
              1), (fun w ↦ sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ))) ⁻¹'
              Set.Ioi (r j)) := by ext w; simp
        rw [hEq]
        exact (MeasurableSet.iInter fun j ↦ (hA j).preimage
            ((ContinuousMap.measurable_eval _).comp continuous_bessel3NormMap.measurable)).inter
          (MeasurableSet.iInter fun j ↦ measurableSet_Ioi.preimage
            ((measurable_intervalMin _ _).comp continuous_bessel3NormMap.measurable))
      have hm_ind : Measurable ({w : Fin 3 → C(unitInterval, ℝ) |
          (∀ j : Fin (m + 2), bessel3NormMap w (τ j) ∈ A j) ∧
          (∀ j : Fin (m +
            1), r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))}.indicator
          (fun w ↦ F (bessel3NormMap w 1))) :=
        (hF.comp ((ContinuousMap.measurable_eval 1).comp
          continuous_bessel3NormMap.measurable)).indicator
          hEv_m
      have _ := isProbabilityMeasure_wiener3PathLaw t₁
      have _ := isProbabilityMeasure_wiener3PathLaw t₂
      have hcat_m : Measurable (fun q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 →
        C(unitInterval, ℝ)) ↦
          fun i : Fin 3 ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)) :=
        measurable_concatPath3 hp0 hp1
      rw [← lintegral_indicator hEv_m, ← ht12, ← map_concatPath_wiener3PathLaw ht₁ ht₂,
        lintegral_map hm_ind hcat_m,
        lintegral_prod (fun q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 → C(unitInterval, ℝ)) ↦
          ({w : Fin 3 → C(unitInterval, ℝ) |
            (∀ j : Fin (m + 2), bessel3NormMap w (τ j) ∈ A j) ∧
            (∀ j : Fin (m +
              1), r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))}.indicator
            (fun w ↦ F (bessel3NormMap w 1))) (fun i ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)))
          (hm_ind.comp hcat_m).aemeasurable]
      let G : ℝ → ℝ≥0∞ := (Set.Ioi (r (Fin.last m))).indicator fun c ↦
        ∫⁻ b in A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m)),
          ENNReal.ofReal ((b / c) *
            (heatGaussDensity (t₂ : ℝ) (b - c) -
             heatGaussDensity (t₂ : ℝ) (c + b - 2 * r (Fin.last m)))) * F b
      have hG_m : Measurable G := by
        have hm2 : Measurable (fun p : ℝ × ℝ ↦
            (A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m))).indicator (fun b ↦
              ENNReal.ofReal ((b / p.1) *
                (heatGaussDensity (t₂ : ℝ) (b - p.1) -
                 heatGaussDensity (t₂ : ℝ) (p.1 + b - 2 * r (Fin.last m)))) * F b) p.2) :=
          ((ENNReal.measurable_ofReal.comp ((measurable_snd.div measurable_fst).mul
            (((measurable_heatGaussDensity (t₂ : ℝ)).comp (measurable_snd.sub measurable_fst)).sub
              ((measurable_heatGaussDensity (t₂ : ℝ)).comp
                ((measurable_fst.add measurable_snd).sub_const _))))).mul
            (hF.comp measurable_snd)).indicator
            (((hA _).inter measurableSet_Ioi).preimage measurable_snd)
        have hEqG : G = (Set.Ioi (r (Fin.last m))).indicator fun c ↦ ∫⁻ b,
            (A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m))).indicator (fun b ↦
              ENNReal.ofReal ((b / c) *
                (heatGaussDensity (t₂ : ℝ) (b - c) -
                 heatGaussDensity (t₂ : ℝ) (c + b - 2 * r (Fin.last m)))) * F b) b := by
          ext c; by_cases hc : c ∈ Set.Ioi (r (Fin.last m))
          · simp only [G, Set.indicator_of_mem hc,
            lintegral_indicator ((hA _).inter measurableSet_Ioi)]
          · simp [G, Set.indicator_of_notMem hc]
        rw [hEqG]; exact hm2.lintegral_prod_right'.indicator measurableSet_Ioi
      have hEv'_m : MeasurableSet {w : Fin 3 → C(unitInterval, ℝ) |
          (∀ j : Fin (m + 1), bessel3NormMap w (τ' j) ∈ A j.castSucc) ∧
          (∀ j : Fin m,
            r j.castSucc < sInf (bessel3NormMap w '' Set.Icc (τ' j.castSucc) (τ' j.succ)))} := by
        have hEq : {w : Fin 3 → C(unitInterval, ℝ) |
              (∀ j : Fin (m + 1), bessel3NormMap w (τ' j) ∈ A j.castSucc) ∧
              (∀ j : Fin m,
                r j.castSucc < sInf (bessel3NormMap w '' Set.Icc (τ' j.castSucc) (τ' j.succ)))} =
            (⋂ j : Fin (m + 1), (fun w ↦ bessel3NormMap w (τ' j)) ⁻¹' A j.castSucc) ∩
            (⋂ j : Fin m,
              (fun w ↦ sInf (bessel3NormMap w '' Set.Icc (τ' j.castSucc) (τ' j.succ))) ⁻¹'
              Set.Ioi (r j.castSucc)) := by ext w; simp
        rw [hEq]
        exact (MeasurableSet.iInter fun j ↦ (hA _).preimage
            ((ContinuousMap.measurable_eval _).comp continuous_bessel3NormMap.measurable)).inter
          (MeasurableSet.iInter fun j ↦ measurableSet_Ioi.preimage
            ((measurable_intervalMin _ _).comp continuous_bessel3NormMap.measurable))
      have hinner : ∀ w₁ : Fin 3 → C(unitInterval, ℝ),
          ∫⁻ w₂, ({w : Fin 3 → C(unitInterval, ℝ) |
              (∀ j : Fin (m + 2), bessel3NormMap w (τ j) ∈ A j) ∧
              (∀ j : Fin (m +
                1), r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))}.indicator
            (fun w ↦ F (bessel3NormMap w 1))) (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i))
            ∂(wiener3PathLaw t₂) =
          {w : Fin 3 → C(unitInterval, ℝ) |
              (∀ j : Fin (m + 1), bessel3NormMap w (τ' j) ∈ A j.castSucc) ∧
              (∀ j : Fin m,
                r j.castSucc <
                  sInf (bessel3NormMap w '' Set.Icc (τ' j.castSucc) (τ' j.succ)))}.indicator
            (fun w ↦ G (bessel3NormMap w 1)) w₁ := fun w₁ ↦ by
        let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ w₁ i 1)
        have hx₁_norm : ‖x₁‖ = bessel3NormMap w₁ 1 := (bessel3NormMap_eq_norm_toLp w₁ 1).symm
        have hcat_left : ∀ (w₂ : Fin 3 → C(unitInterval, ℝ)) (s : unitInterval)
            (hs : (s : ℝ) ≤ (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))),
            bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) s =
              bessel3NormMap w₁ (Set.projIcc 0 1 zero_le_one ((s : ℝ) / ((t₁ : ℝ) / ((t₁ : ℝ) +
                (t₂ : ℝ))))) :=
          fun w₂ s hs ↦ by
            simp only [bessel3NormMap_apply, concatUnitPath_apply]
            simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
        have hcat_τ : ∀ (w₂ : Fin 3 → C(unitInterval, ℝ)) (j : Fin (m + 1)),
            bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) (τ j.castSucc) =
              bessel3NormMap w₁ (τ' j) := fun w₂ j ↦ by
          have hs : (τ j.castSucc : ℝ) ≤ (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) := by
            rw [hp_val]; exact div_le_div_of_nonneg_right
              (NNReal.coe_le_coe.mpr
                (hu_strict.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))))
              htot_pos.le
          rw [hcat_left w₂ _ hs]; congr 1
          have hdiv : (τ j.castSucc : ℝ) / ((t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) = (τ' j : ℝ) := by
            simp only [τ, τ', u', hp_val, t₁]; field_simp [htot_pos.ne',
              (NNReal.coe_pos.mpr ht₁).ne']
          rw [hdiv, Set.projIcc_val]
        have hcat_img_prev : ∀ (w₂ : Fin 3 → C(unitInterval, ℝ)) (j : Fin m),
            bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) ''
              Set.Icc (τ j.castSucc.castSucc) (τ j.succ.castSucc) =
            bessel3NormMap w₁ '' Set.Icc (τ' j.castSucc) (τ' j.succ) := fun w₂ j ↦ by
          ext y; constructor
          · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
            have hs_le : (s : ℝ) ≤ (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) := by
              have h1 : (s : ℝ) ≤ (τ j.succ.castSucc : ℝ) := hs2
              have h2 : (τ j.succ.castSucc : ℝ) ≤ (t₁ : ℝ) / (u (Fin.last (m + 1)) : ℝ) :=
                div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr
                  (hu_strict.monotone
                    (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)))) htot_pos.le
              linarith [hp_val]
            rw [hcat_left w₂ s hs_le]
            refine ⟨Set.projIcc 0 1 zero_le_one ((s : ℝ) / ((t₁ : ℝ) / ((t₁ : ℝ) +
              (t₂ : ℝ)))), ?_, rfl⟩
            have hmem : (s : ℝ) / ((t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg s.property.1 hp0.le, (div_le_one hp0).mpr hs_le⟩
            rw [Set.projIcc_of_mem zero_le_one hmem]
            constructor
            · change (τ' j.castSucc : ℝ) ≤ _
              rw [le_div_iff₀ hp0, hp_val]
              have := show (τ j.castSucc.castSucc : ℝ) ≤ (s : ℝ) from hs1
              simpa [τ, τ', u', t₁, div_mul_div_cancel₀ (NNReal.coe_pos.mpr ht₁).ne'] using this
            · change _ ≤ (τ' j.succ : ℝ)
              rw [div_le_iff₀ hp0, hp_val]
              have := show (s : ℝ) ≤ (τ j.succ.castSucc : ℝ) from hs2
              simpa [τ, τ', u', t₁, div_mul_div_cancel₀ (NNReal.coe_pos.mpr ht₁).ne'] using this
          · rintro ⟨s', ⟨hs1, hs2⟩, rfl⟩
            let sv : ℝ := (s' : ℝ) * ((t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)))
            have hsv_mem : sv ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg s'.property.1 hp0.le, by nlinarith [s'.property.1, s'.property.2, hp0,
                  hp1]⟩
            have hsv_le : sv ≤ (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) :=
              mul_le_of_le_one_left hp0.le s'.property.2
            refine ⟨⟨sv, hsv_mem⟩, ⟨?_, ?_⟩, ?_⟩
            · change (τ j.castSucc.castSucc : ℝ) ≤ sv
              dsimp only [sv]; rw [hp_val]
              have h1 := mul_le_mul_of_nonneg_right (show (τ' j.castSucc : ℝ) ≤ (s' : ℝ) from hs1)
                (div_nonneg (NNReal.coe_pos.mpr ht₁).le htot_pos.le)
              simpa [τ, τ', u', t₁, div_mul_div_cancel₀ (NNReal.coe_pos.mpr ht₁).ne'] using h1
            · change sv ≤ (τ j.succ.castSucc : ℝ)
              dsimp only [sv]; rw [hp_val]
              have h2 := mul_le_mul_of_nonneg_right (show (s' : ℝ) ≤ (τ' j.succ : ℝ) from hs2)
                (div_nonneg (NNReal.coe_pos.mpr ht₁).le htot_pos.le)
              simpa [τ, τ', u', t₁, div_mul_div_cancel₀ (NNReal.coe_pos.mpr ht₁).ne'] using h2
            · rw [hcat_left w₂ ⟨sv, hsv_mem⟩ hsv_le]; congr 1
              simp [sv, mul_div_cancel_right₀ _ hp0.ne']
        have hcat_last_img : ∀ (w₂ : Fin 3 → C(unitInterval, ℝ)), (∀ i, w₂ i 0 = 0) →
            bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) ''
              Set.Icc (τ (Fin.last m).castSucc) (τ (Fin.last (m + 1))) =
            Set.range (norm3Path x₁ w₂) := fun w₂ hw₂0 ↦ by
          have hτ_last_prev : (τ (Fin.last m).castSucc : ℝ) = (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) := by
            simp [τ, t₁, hp_val]
          have hτ_last : (τ (Fin.last (m + 1)) : ℝ) = 1 := div_self htot_pos.ne'
          ext y; constructor
          · rintro ⟨s, ⟨hs1, _⟩, rfl⟩
            have hge : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) ≤ (s : ℝ) := hτ_last_prev ▸ hs1
            by_cases hEq : (s : ℝ) = (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))
            · refine ⟨0, ?_⟩
              rw [hcat_left w₂ s hEq.le, hEq, div_self hp0.ne', Set.projIcc_right,
                bessel3NormMap_eq_norm_toLp]
              have hz : (WithLp.toLp 2 (fun i : Fin 3 ↦ w₂ i 0) : EuclideanSpace ℝ (Fin 3)) =
                0 := by
                ext i; exact hw₂0 i
              simp [norm3Path_apply, x₁, hz]
            · have hgt : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) < (s : ℝ) :=
              lt_of_le_of_ne hge (Ne.symm hEq)
              let q : unitInterval := Set.projIcc 0 1 zero_le_one
                (((s : ℝ) - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) / (1 - (t₁ : ℝ) / ((t₁ : ℝ) +
                  (t₂ : ℝ))))
              refine ⟨q, ?_⟩
              rw [bessel3NormMap_eq_norm_toLp]; simp only [norm3Path_apply, x₁]
              congr 1; ext i; simp only [PiLp.add_apply, concatUnitPath_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
                hw₂0 i, sub_zero, q]
          · rintro ⟨q, rfl⟩
            let sv : ℝ := (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) +
              (q : ℝ) * (1 - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)))
            have hsv_mem : sv ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by nlinarith [hp0, hp1, q.property.1], by nlinarith [hp0, hp1, q.property.2]⟩
            refine ⟨⟨sv, hsv_mem⟩, ⟨?_, ?_⟩, ?_⟩
            · change (τ (Fin.last m).castSucc : ℝ) ≤ sv; rw [hτ_last_prev]
              nlinarith [q.property.1, sub_pos.mpr hp1]
            · change sv ≤ (τ (Fin.last (m + 1)) : ℝ); rw [hτ_last]; exact hsv_mem.2
            · by_cases hq0 : (q : ℝ) = 0
              · have hsv_eq : sv = (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) := by simp [sv, hq0]
                have hdiv : ((⟨sv, hsv_mem⟩ : unitInterval) : ℝ) / ((t₁ : ℝ) / ((t₁ : ℝ) +
                  (t₂ : ℝ))) = 1 := by
                  change sv / ((t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) = 1
                  rw [hsv_eq, div_self hp0.ne']
                have hz : (WithLp.toLp 2 (fun i : Fin 3 ↦ w₂ i q) : EuclideanSpace ℝ (Fin 3)) =
                  0 := by
                  ext i; rw [show q = 0 from Subtype.ext hq0]; exact hw₂0 i
                rw [hcat_left w₂ ⟨sv, hsv_mem⟩ hsv_eq.le, hdiv,
                  Set.projIcc_right, bessel3NormMap_eq_norm_toLp]
                simp [norm3Path_apply, x₁, hz]
              · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.property.1 (Ne.symm hq0)
                have hgt : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) < sv := by
                  dsimp only [sv]; nlinarith [sub_pos.mpr hp1]
                rw [bessel3NormMap_eq_norm_toLp]; simp only [norm3Path_apply, x₁]
                congr 1; ext i; simp only [PiLp.add_apply, concatUnitPath_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
                  hw₂0 i, sub_zero]
                have hq_eq : Set.projIcc 0 1 zero_le_one
                    ((sv - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) /
                      (1 - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)))) = q := by
                  simp [sv, mul_div_cancel_right₀ _ (sub_pos.mpr hp1).ne']
                rw [hq_eq]
        by_cases h1 : (∀ j : Fin (m + 1), bessel3NormMap w₁ (τ' j) ∈ A j.castSucc) ∧
            (∀ j : Fin m,
              r j.castSucc < sInf (bessel3NormMap w₁ '' Set.Icc (τ' j.castSucc) (τ' j.succ)))
        · rw [Set.indicator_of_mem h1]
          by_cases hxr : r (Fin.last m) < ‖x₁‖
          · have hG_val : G (bessel3NormMap w₁ 1) =
                ∫⁻ b in A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m)),
                  ENNReal.ofReal ((b / ‖x₁‖) *
                    (heatGaussDensity (t₂ : ℝ) (b - ‖x₁‖) -
                     heatGaussDensity (t₂ : ℝ) (‖x₁‖ + b - 2 * r (Fin.last m)))) * F b := by
              rw [← hx₁_norm]; exact Set.indicator_of_mem hxr _
            have hS_eq : {w : Fin 3 → C(unitInterval, ℝ) |
                (∀ u : unitInterval, r (Fin.last m) < norm3Path x₁ w u) ∧
                  norm3Path x₁ w 1 ∈ A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m))} =
                {w : Fin 3 → C(unitInterval, ℝ) | ∀ u : unitInterval,
                  r (Fin.last m) < norm3Path x₁ w u} ∩
                  (fun w ↦ norm3Path x₁ w 1) ⁻¹' (A (Fin.last (m +
                    1)) ∩ Set.Ioi (r (Fin.last m))) := rfl
            rw [hG_val, ← lintegral_wiener3PathLaw_forall_gt_norm ht₂ (hr (Fin.last m)) hxr
              ((hA _).inter measurableSet_Ioi) Set.inter_subset_right hF, hS_eq,
              ← lintegral_indicator
                ((isOpen_forall_gt_norm3 x₁ (r (Fin.last m))).measurableSet.inter
                (((hA _).inter measurableSet_Ioi).preimage (measurable_norm3_eval x₁ 1)))]
            refine lintegral_congr_ae ?_
            filter_upwards [ae_eval_zero_wiener3PathLaw t₂] with w₂ hw₂0
            have hcat1 : bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) 1 =
                norm3Path x₁ w₂ 1 := by
              rw [bessel3NormMap_eq_norm_toLp]; simp only [norm3Path_apply, x₁]
              congr 1; ext i; simp only [PiLp.add_apply, concatUnitPath_apply, Set.Icc.coe_one,
                  ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp1)),
                hw₂0 i, sub_zero, div_self (sub_pos.mpr hp1).ne', Set.projIcc_right]; rfl
            have hτ1 : τ (Fin.last (m + 1)) = 1 := by ext; exact div_self htot_pos.ne'
            have hiff : ((∀ j : Fin (m +
              2), bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) (τ j) ∈ A j) ∧
                (∀ j : Fin (m +
                  1), r j < sInf (bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) ''
                  Set.Icc (τ j.castSucc) (τ j.succ)))) ↔
                ((∀ s : unitInterval, r (Fin.last m) < norm3Path x₁ w₂ s) ∧
                  norm3Path x₁ w₂ 1 ∈ A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m))) := by
              constructor
              · rintro ⟨ha, hm_min⟩
                have hlast := hm_min (Fin.last m)
                rw [show (Fin.last m).succ =
                  Fin.last (m + 1) from rfl, hcat_last_img w₂ hw₂0] at hlast
                have hall : ∀ s : unitInterval, r (Fin.last m) < norm3Path x₁ w₂ s := by
                  have hrange : Set.range (norm3Path x₁ w₂) =
                    (norm3Path x₁ w₂) '' Set.Icc (0 : unitInterval) 1 := by
                    ext y; exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ⟨t.property.1, t.property.2⟩, ht⟩, fun ⟨t, _,
                        ht⟩ ↦ ⟨t, ht⟩⟩
                  rw [hrange] at hlast
                  exact (forall_gt_iff_lt_pathMin (norm3Path x₁ w₂) (r (Fin.last m))).mpr hlast
                have hA_last : norm3Path x₁ w₂ 1 ∈ A (Fin.last (m + 1)) := by
                  have := ha (Fin.last (m + 1)); rwa [hτ1, hcat1] at this
                exact ⟨hall, hA_last, hall 1⟩
              · rintro ⟨hall, hA_last, _⟩
                refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
                · refine Fin.lastCases ?_ (fun k ↦ ?_) j
                  · rwa [hτ1, hcat1]
                  · rw [hcat_τ w₂ k]; exact h1.1 k
                · refine Fin.lastCases ?_ (fun k ↦ ?_) j
                  · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, hcat_last_img w₂ hw₂0]
                    have hrange : Set.range (norm3Path x₁ w₂) =
                      (norm3Path x₁ w₂) '' Set.Icc (0 : unitInterval) 1 := by
                      ext y; exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ⟨t.property.1, t.property.2⟩, ht⟩, fun ⟨t,
                          _, ht⟩ ↦ ⟨t, ht⟩⟩
                    rw [hrange]
                    exact (forall_gt_iff_lt_pathMin (norm3Path x₁ w₂) (r (Fin.last m))).mp hall
                  · rw [show k.castSucc.succ = k.succ.castSucc from rfl, hcat_img_prev w₂ k]
                    exact h1.2 k
            by_cases h2 : (∀ s : unitInterval, r (Fin.last m) < norm3Path x₁ w₂ s) ∧
                norm3Path x₁ w₂ 1 ∈ A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m))
            · rw [Set.indicator_of_mem (hiff.mpr h2),
              Set.indicator_of_mem (show w₂ ∈ _ ∩ _ from h2), hcat1]
            · rw [Set.indicator_of_notMem (mt hiff.mp h2),
              Set.indicator_of_notMem (show w₂ ∉ _ ∩ _ from h2)]
          · rw [← hx₁_norm, show G ‖x₁‖ = 0 from Set.indicator_of_notMem
              (show ‖x₁‖ ∉ Set.Ioi (r (Fin.last m)) from hxr) _]
            refine (lintegral_eq_zero_iff (hm_ind.comp (hcat_m.comp
              (measurable_const.prodMk measurable_id)))).mpr ?_
            filter_upwards [ae_eval_zero_wiener3PathLaw t₂] with w₂ hw₂0
            change ({w : Fin 3 → C(unitInterval, ℝ) |
                (∀ j : Fin (m + 2), bessel3NormMap w (τ j) ∈ A j) ∧
                (∀ j : Fin (m +
                  1), r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))}.indicator
              (fun w ↦ F (bessel3NormMap w 1))) (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) = 0
            refine Set.indicator_of_notMem (fun hcat ↦ hxr ?_) _
            have hlast := hcat.2 (Fin.last m)
            rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, hcat_last_img w₂ hw₂0] at hlast
            have hrange : Set.range (norm3Path x₁ w₂) =
              (norm3Path x₁ w₂) '' Set.Icc (0 : unitInterval) 1 := by
              ext y; exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ⟨t.property.1, t.property.2⟩, ht⟩, fun ⟨t, _, ht⟩ ↦
                  ⟨t, ht⟩⟩
            rw [hrange] at hlast
            have h0 := (forall_gt_iff_lt_pathMin (norm3Path x₁ w₂) (r (Fin.last m))).mpr hlast 0
            have hz : (WithLp.toLp 2 (fun i : Fin 3 ↦ w₂ i 0) : EuclideanSpace ℝ (Fin 3)) = 0 := by
              ext i; exact hw₂0 i
            simpa [norm3Path_apply, hz] using h0
        · rw [Set.indicator_of_notMem h1]
          refine (lintegral_eq_zero_iff (hm_ind.comp (hcat_m.comp
            (measurable_const.prodMk measurable_id)))).mpr (Eventually.of_forall fun w₂ ↦ ?_)
          change ({w : Fin 3 → C(unitInterval, ℝ) |
              (∀ j : Fin (m + 2), bessel3NormMap w (τ j) ∈ A j) ∧
              (∀ j : Fin (m +
                1), r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))}.indicator
            (fun w ↦ F (bessel3NormMap w 1))) (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) = 0
          refine Set.indicator_of_notMem (fun hcat ↦ h1 ⟨fun k ↦ ?_, fun k ↦ ?_⟩) _
          · rw [← hcat_τ w₂ k]; exact hcat.1 k.castSucc
          · rw [← hcat_img_prev w₂ k]; exact hcat.2 k.castSucc
      rw [lintegral_congr hinner, lintegral_indicator hEv'_m]
      have hIH := lintegral_wiener3PathLaw_eval_and_intervalMin_gt m u' hu'0 hu'_strict
        (fun j ↦ A j.castSucc) (fun j ↦ hA j.castSucc) (fun j ↦ hApos j.castSucc)
        (fun j ↦ r j.castSucc) (fun j ↦ hr j.castSucc) G hG_m
      dsimp only at hIH
      rw [hIH]
      let e_fin := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m +
        1))).symm
      have hvol := (MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
      rw [← hvol.lintegral_comp_emb e_fin.measurableEmbedding]
      rw [Measure.volume_eq_prod, lintegral_prod_symm]
      swap
      · refine ((ENNReal.measurable_ofReal.comp ?_).mul
          (hF.comp (measurable_pi_apply (Fin.last (m + 1))))).indicator ?_ |>.comp
          e_fin.measurable |>.aemeasurable
        · have hm_levy : Measurable (fun a : Fin (m + 2) → ℝ ↦ levyHitDensity (a 0) (u 0)) := by
            have hpos : (0 : ℝ) < (u 0 : ℝ) := NNReal.coe_pos.mpr hu0
            have hEq : (fun a : Fin (m + 2) → ℝ ↦ levyHitDensity (a 0) (u 0)) =
                fun a ↦ (a 0 / Real.sqrt (2 * Real.pi * (u 0 : ℝ) ^ 3)) *
                  Real.exp (-(a 0) ^ 2 / (2 * (u 0 : ℝ))) :=
              funext fun a ↦ levyHitDensity_of_pos (a 0) hpos
            rw [hEq]; fun_prop
          exact ((measurable_const.mul (measurable_pi_apply (Fin.last (m + 1)))).mul hm_levy).mul
            (Finset.measurable_prod Finset.univ fun j _ ↦
              ((measurable_heatGaussDensity _).comp
                ((measurable_pi_apply (j.succ : Fin (m + 2))).sub
                  (measurable_pi_apply (j.castSucc : Fin (m + 2))))).sub
              ((measurable_heatGaussDensity _).comp
                (((measurable_pi_apply (j.castSucc : Fin (m + 2))).add
                  (measurable_pi_apply (j.succ : Fin (m + 2)))).sub_const _)))
        · have hEqS : {a : Fin (m + 2) → ℝ | (∀ j, a j ∈ A j) ∧
                (∀ j : Fin (m + 1), r j < a j.castSucc ∧ r j < a j.succ)} =
              (⋂ j : Fin (m + 2), (fun a : Fin (m + 2) → ℝ ↦ a j) ⁻¹' A j) ∩
              (⋂ j : Fin (m + 1), ((fun a : Fin (m + 2) → ℝ ↦ a j.castSucc) ⁻¹' Set.Ioi (r j)) ∩
                ((fun a : Fin (m + 2) → ℝ ↦ a j.succ) ⁻¹' Set.Ioi (r j))) := by ext a; simp
          rw [hEqS]
          exact (MeasurableSet.iInter fun j ↦ (hA j).preimage (measurable_pi_apply j)).inter
            (MeasurableSet.iInter fun j ↦ (measurableSet_Ioi.preimage (measurable_pi_apply _)).inter
              (measurableSet_Ioi.preimage (measurable_pi_apply _)))
      refine lintegral_congr fun a' ↦ ?_
      have he_last : ∀ b : ℝ, e_fin (b, a') (Fin.last (m + 1)) = b := fun b ↦ by
        simp [e_fin, MeasurableEquiv.piFinSuccAbove]
      have he_cast : ∀ (b : ℝ) (j : Fin (m + 1)), e_fin (b, a') j.castSucc = a' j := fun b j ↦ by
        simp [e_fin, MeasurableEquiv.piFinSuccAbove]
      by_cases ha' : (∀ j : Fin (m + 1), a' j ∈ A j.castSucc) ∧
          (∀ j : Fin m, r j.castSucc < a' j.castSucc ∧ r j.castSucc < a' j.succ)
      · rw [Set.indicator_of_mem ha']
        by_cases hcr : r (Fin.last m) < a' (Fin.last m)
        · rw [show G (a' (Fin.last m)) = ∫⁻ b in A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m)),
              ENNReal.ofReal ((b / a' (Fin.last m)) *
                (heatGaussDensity (t₂ : ℝ) (b - a' (Fin.last m)) -
                 heatGaussDensity (t₂ : ℝ) (a' (Fin.last m) + b - 2 * r (Fin.last m)))) * F b from
            Set.indicator_of_mem hcr _, ← lintegral_indicator ((hA _).inter measurableSet_Ioi),
            ← lintegral_const_mul _ (by
              refine ((ENNReal.measurable_ofReal.comp ((measurable_id.div_const _).mul
                (((measurable_heatGaussDensity _).comp (measurable_id.sub_const _)).sub
                  ((measurable_heatGaussDensity _).comp
                    ((measurable_const.add measurable_id).sub_const _))))).mul hF).indicator
                ((hA _).inter measurableSet_Ioi))]
          refine lintegral_congr fun b ↦ ?_
          have hiff_b : ((∀ j : Fin (m + 2), e_fin (b, a') j ∈ A j) ∧
              (∀ j : Fin (m + 1), r j < e_fin (b, a') j.castSucc ∧ r j < e_fin (b, a') j.succ)) ↔
              b ∈ A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m)) := by
            constructor
            · rintro ⟨hAj, hrj⟩
              have h1 := hAj (Fin.last (m + 1)); rw [he_last] at h1
              have h2 := (hrj (Fin.last m)).2
              rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, he_last] at h2
              exact ⟨h1, h2⟩
            · rintro ⟨hbA, hbr⟩
              refine ⟨fun j ↦ Fin.lastCases (by rwa [he_last])
                (fun k ↦ by rw [he_cast]; exact ha'.1 k) j,
                fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j⟩
              · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, he_cast, he_last]
                exact ⟨hcr, hbr⟩
              · rw [show k.castSucc.succ = k.succ.castSucc from rfl, he_cast, he_cast]
                exact ha'.2 k
          by_cases hb : b ∈ A (Fin.last (m + 1)) ∩ Set.Ioi (r (Fin.last m))
          · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hiff_b.mpr hb), he_last,
              show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, he_cast,
              Fin.prod_univ_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from rfl,
              he_cast, he_last]
            have hprod_eq : ∏ j : Fin m,
                (heatGaussDensity ((u j.castSucc.succ : ℝ) - (u j.castSucc.castSucc : ℝ))
                    (e_fin (b, a') j.castSucc.succ - e_fin (b, a') j.castSucc.castSucc) -
                 heatGaussDensity ((u j.castSucc.succ : ℝ) - (u j.castSucc.castSucc : ℝ))
                    (e_fin (b, a') j.castSucc.castSucc +
                      e_fin (b, a') j.castSucc.succ - 2 * r j.castSucc)) =
                ∏ j : Fin m,
                  (heatGaussDensity ((u' j.succ : ℝ) - (u' j.castSucc : ℝ)) (a' j.succ -
                    a' j.castSucc) -
                   heatGaussDensity ((u' j.succ : ℝ) - (u' j.castSucc : ℝ))
                     (a' j.castSucc + a' j.succ - 2 * r j.castSucc)) :=
              Finset.prod_congr rfl fun j _ ↦ by
                simp only [show j.castSucc.succ = j.succ.castSucc from rfl, he_cast, u']
            rw [hprod_eq]
            have hc_pos : 0 < a' (Fin.last m) := (hr (Fin.last m)).trans hcr
            have hb_pos : 0 < b := (hr (Fin.last m)).trans hb.2
            have h0_pos : 0 < a' 0 := hApos 0 (ha'.1 0)
            have hprod_nn : 0 ≤ ∏ j : Fin m,
                (heatGaussDensity ((u' j.succ : ℝ) - (u' j.castSucc : ℝ)) (a' j.succ -
                  a' j.castSucc) -
                 heatGaussDensity ((u' j.succ : ℝ) - (u' j.castSucc : ℝ))
                   (a' j.castSucc + a' j.succ - 2 * r j.castSucc)) :=
              Finset.prod_nonneg fun j _ ↦ heatGaussDensity_sub_nonneg
                (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hu'_strict (Fin.castSucc_lt_succ (i := j)))))
                (ha'.2 j).1.le (ha'.2 j).2.le
            have ht2_coe : (t₂ : ℝ) =
              (u (Fin.last (m + 1)) : ℝ) - (u (Fin.last m).castSucc : ℝ) := by
              rw [NNReal.coe_sub ht_lt.le]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity)
              (levyHitDensity_nonneg h0_pos.le _)) hprod_nn), ht2_coe]
            congr 2; field_simp [hc_pos.ne']; ring
          · rw [Set.indicator_of_notMem hb, mul_zero, Set.indicator_of_notMem (mt hiff_b.mp hb)]
        · rw [show G (a' (Fin.last m)) = 0 from Set.indicator_of_notMem hcr _, mul_zero]
          symm
          refine (lintegral_congr fun b ↦ Set.indicator_of_notMem (fun h ↦ hcr ?_) _).trans
            lintegral_zero
          have := (h.2 (Fin.last m)).1; rwa [he_cast] at this
      · rw [Set.indicator_of_notMem ha']
        symm
        refine (lintegral_congr fun b ↦ Set.indicator_of_notMem (fun h ↦ ha' ⟨fun k ↦ ?_,
          fun k ↦ ?_⟩) _).trans
          (lintegral_zero)
        · have := h.1 k.castSucc; rwa [he_cast] at this
        · have := h.2 k.castSucc
          rwa [show k.castSucc.succ = k.succ.castSucc from rfl, he_cast, he_cast] at this

private lemma ae_forall_Icc_pos_stdBrownianExcursionMeasure {s T : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hsT : s ≤ T) (hT1 : (T : ℝ) < 1) :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ t ∈ Set.Icc s T, 0 < e t := by
  have hT0 : 0 < (T : ℝ) := lt_of_lt_of_le hs0 hsT
  by_cases hsEq : s = T
  · subst hsEq
    filter_upwards [ae_eval_pos_stdBrownianExcursionMeasure hT0 hT1] with e he t ht
    have ht' : t = s := le_antisymm ht.2 ht.1
    rwa [ht']
  · have hlt : (s : ℝ) < (T : ℝ) := lt_of_le_of_ne hsT (fun h ↦ hsEq (Subtype.ext h))
    let t₁ : ℝ≥0 := ⟨(s : ℝ), s.property.1⟩
    let t₂ : ℝ≥0 := ⟨(T : ℝ) - (s : ℝ), sub_nonneg.mpr hsT⟩
    have ht₁ : 0 < t₁ := NNReal.coe_pos.mp hs0
    have ht₂ : 0 < t₂ := NNReal.coe_pos.mp (sub_pos.mpr hlt)
    have ht12 : t₁ + t₂ = ⟨(T : ℝ), T.property.1⟩ := by
      ext; change (s : ℝ) + ((T : ℝ) - (s : ℝ)) = (T : ℝ); ring
    have _ := isProbabilityMeasure_wiener3PathLaw t₁
    have _ := isProbabilityMeasure_wiener3PathLaw t₂
    have _ := isProbabilityMeasure_wiener3PathLaw ⟨(T : ℝ), T.property.1⟩
    let p : ℝ := (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))
    have hp0 : 0 < p :=
      div_pos (NNReal.coe_pos.mpr ht₁) (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))
    have hp1 : p < 1 := (div_lt_one (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))).mpr
      (lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht₂))
    have hp_val : p = (s : ℝ) / (T : ℝ) := by
      dsimp only [p]; rw [← NNReal.coe_add, ht12]; rfl
    let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
    have hE_m : MeasurableSet {w : Fin 3 →
      C(unitInterval, ℝ) | ∀ u ∈ Set.Icc pI 1, 0 < bessel3NormMap w u} := by
      have hEq : {w : Fin 3 → C(unitInterval, ℝ) | ∀ u ∈ Set.Icc pI 1, 0 < bessel3NormMap w u} =
          (fun w ↦ sInf (bessel3NormMap w '' Set.Icc pI 1)) ⁻¹' Set.Ioi 0 := by
        ext w; exact (sInf_image_Icc_gt_iff pI.property.2 0).symm
      rw [hEq]; exact measurableSet_Ioi.preimage ((measurable_intervalMin pI 1).comp
        continuous_bessel3NormMap.measurable)
    have hW_ae : ∀ᵐ w ∂(wiener3PathLaw ⟨(T : ℝ), T.property.1⟩), ∀ u ∈ Set.Icc pI 1,
      0 < bessel3NormMap w u := by
      rw [← ht12, ← map_concatPath_wiener3PathLaw ht₁ ht₂]
      have hcat_m : Measurable (fun q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 →
        C(unitInterval, ℝ)) ↦
          fun i : Fin 3 ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)) :=
        measurable_concatPath3 hp0 hp1
      refine (ae_map_iff hcat_m.aemeasurable hE_m).mpr ?_
      rw [ae_iff]
      have hcomp_m : MeasurableSet {q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 →
        C(unitInterval, ℝ)) |
          ¬(∀ u ∈ Set.Icc pI 1,
            0 < bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)) u)} :=
        (hE_m.preimage hcat_m).compl
      rw [Measure.prod_apply hcomp_m]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hcomp_m)).mpr ?_
      have hw1_pos : ∀ᵐ w₁ ∂(wiener3PathLaw t₁), 0 < ‖WithLp.toLp 2 (fun i ↦ w₁ i 1)‖ := by
        have hm_n1 : Measurable (fun y : Fin 3 →
          ℝ ↦ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖) :=
          continuous_norm.measurable.comp (WithLp.measurable_toLp 2 _)
        have hm_pi1 : Measurable (fun (w₁ : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ w₁ i 1) :=
          measurable_pi_iff.mpr fun i ↦
            (ContinuousMap.measurable_eval 1).comp (measurable_pi_apply i)
        have hm_n : Measurable (fun w₁ : Fin 3 → C(unitInterval, ℝ) ↦
            ‖(WithLp.toLp 2 (fun i ↦ w₁ i 1) : EuclideanSpace ℝ (Fin 3))‖) :=
          hm_n1.comp hm_pi1
        have hmap : (wiener3PathLaw t₁).map (fun w₁ : Fin 3 → C(unitInterval, ℝ) ↦
            ‖(WithLp.toLp 2 (fun i ↦ w₁ i 1) : EuclideanSpace ℝ (Fin 3))‖) =
            chiMeasure 3 (Real.sqrt (t₁ : ℝ)) := by
          rw [show (fun w₁ : Fin 3 → C(unitInterval, ℝ) ↦
              ‖(WithLp.toLp 2 (fun i ↦ w₁ i 1) : EuclideanSpace ℝ (Fin 3))‖) =
              (fun y : Fin 3 → ℝ ↦ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖) ∘
                (fun w₁ i ↦ w₁ i 1) from rfl,
            ← Measure.map_map hm_n1 hm_pi1,
            map_eval_one_wiener3PathLaw ht₁, TauCeti.Probability.map_norm_pi_gaussianReal ht₁.ne']
          simp [Fintype.card_fin]
        exact (ae_map_iff hm_n.aemeasurable measurableSet_Ioi).mp
          (hmap ▸ TauCeti.Probability.ae_pos_chiMeasure (by norm_num))
      filter_upwards [hw1_pos] with w₁ hw₁
      let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ w₁ i 1)
      have hpos2 : ∀ᵐ w₂ ∂(wiener3PathLaw t₂), ∀ q : unitInterval, 0 < norm3Path x₁ w₂ q := by
        rw [ae_iff]
        have hcompl := prob_compl_eq_zero_iff (isOpen_forall_gt_norm3 x₁ 0).measurableSet |>.mpr
          (wiener3PathLaw_forall_pos_norm ht₂ hw₁)
        exact hcompl
      refine measure_mono_null (fun w₂ hw₂ ↦ ?_)
        (ae_iff.mp (hpos2.and (ae_eval_zero_wiener3PathLaw t₂)))
      intro ⟨hgood, hw₂0⟩; apply hw₂; intro u ⟨hu1, _⟩
      by_cases hEq : (u : ℝ) = p
      · have hcat : bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) u = ‖x₁‖ := by
          rw [bessel3NormMap_eq_norm_toLp]; congr 1; ext i
          simp only [concatUnitPath_apply]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hEq.le h)]
          simp only [hEq, div_self hp0.ne', Set.projIcc_right, x₁]; rfl
        rw [hcat]; exact hw₁
      · have hgt : p < (u : ℝ) := lt_of_le_of_ne hu1 (Ne.symm hEq)
        let q : unitInterval := Set.projIcc 0 1 zero_le_one (((u : ℝ) - p) / (1 - p))
        have hcat : bessel3NormMap (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) u =
          norm3Path x₁ w₂ q := by
          rw [bessel3NormMap_eq_norm_toLp]; simp only [norm3Path_apply, x₁]
          congr 1; ext i; simp only [PiLp.add_apply, concatUnitPath_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
            hw₂0 i, sub_zero, q]
        rw [hcat]; exact hgood q
    have hB_ae : ∀ᵐ w ∂(Measure.pi fun _ : Fin 3 ↦
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))),
        ∀ u ∈ Set.Icc pI 1, 0 < bessel3NormMap (fun i ↦ resPath T (w i)) u := by
      have hm_res : Measurable (fun (w : Fin 3 →
        C(unitInterval, ℝ)) (i : Fin 3) ↦ resPath T (w i)) :=
        measurable_pi_iff.mpr fun i ↦ (continuous_resPath T).measurable.comp (measurable_pi_apply i)
      refine (ae_map_iff hm_res.aemeasurable hE_m).mp ?_
      rw [map_resPath_stdBridgeTripleMeasure hT0 hT1]
      exact hW_ae.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
        (withDensity_absolutelyContinuous _ _))
    rw [coe_stdBrownianExcursionMeasure]
    have hS_m : MeasurableSet {e : C(unitInterval, ℝ) | ∀ t ∈ Set.Icc s T, 0 < e t} := by
      have hEq : {e : C(unitInterval, ℝ) | ∀ t ∈ Set.Icc s T, 0 < e t} =
          (fun e : C(unitInterval, ℝ) ↦ sInf (e '' Set.Icc s T)) ⁻¹' Set.Ioi 0 := by
        ext e; exact (sInf_image_Icc_gt_iff hsT 0).symm
      rw [hEq]; exact measurableSet_Ioi.preimage (measurable_intervalMin s T)
    refine (ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable hS_m).mpr ?_
    filter_upwards [hB_ae] with w hw t ⟨ht1, ht2⟩
    have hmem : (t : ℝ) / (T : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.property.1 hT0.le, (div_le_one hT0).mpr ht2⟩
    have hu_mem : (⟨(t : ℝ) / (T : ℝ), hmem⟩ : unitInterval) ∈ Set.Icc pI 1 :=
      ⟨by change p ≤ (t : ℝ) / (T : ℝ); rw [hp_val]; exact div_le_div_of_nonneg_right ht1 hT0.le,
       hmem.2⟩
    have hval := hw ⟨(t : ℝ) / (T : ℝ), hmem⟩ hu_mem
    simpa [bessel3NormMap_apply, resPath_apply, div_mul_cancel₀ _ hT0.ne'] using hval

/-- **Multi-interval survival probability of `stdBrownianExcursionMeasure`**: for `k ≥ 1`,
strictly increasing interior times `0 < u 0 < ... < u ⟨k - 1, _⟩ < 1`, measurable
`A_a j ⊆ (0, ∞)`, and positive lower thresholds `r j > 0`, the joint probability that
`e (u j) ∈ A_a j` and `r j < sInf (e '' Set.Icc (u j) (u (j + 1)))` equals the `k`-fold integral
against the explicit product of Lévy first-passage and killed one-dimensional heat densities. -/
theorem measure_eval_and_intervalMin_gt_stdBrownianExcursionMeasure {k : ℕ} (hk : 0 < k)
    {u : Fin k → unitInterval} (hu0 : 0 < (u ⟨0, hk⟩ : ℝ))
    (hu_strict : StrictMono u) (hu1 : (u ⟨k - 1, by omega⟩ : ℝ) < 1)
    {A_a : Fin k → Set ℝ} (hA : ∀ j, MeasurableSet (A_a j)) (hApos : ∀ j, A_a j ⊆ Set.Ioi 0)
    {r : Fin (k - 1) → ℝ} (hr : ∀ j, 0 < r j) :
    (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ))
        {e | (∀ j : Fin k, e (u j) ∈ A_a j) ∧
          (∀ j : Fin (k - 1),
            r j < sInf (e '' Set.Icc (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩)))} =
      ∫⁻ a : Fin k → ℝ,
        ({a : Fin k → ℝ | (∀ j, a j ∈ A_a j) ∧
            (∀ j : Fin (k - 1),
              r j < a ⟨j.val, by omega⟩ ∧ r j < a ⟨j.val + 1, by omega⟩)}).indicator
          (fun a ↦ ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) *
            levyHitDensity (a ⟨0, hk⟩) (u ⟨0, hk⟩ : ℝ) *
            (∏ j : Fin (k - 1),
              (heatGaussDensity ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
                  (a ⟨j.val + 1, by omega⟩ - a ⟨j.val, by omega⟩) -
               heatGaussDensity ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
                  (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * r j))) *
            levyHitDensity (a ⟨k - 1, by omega⟩) (1 - (u ⟨k - 1, by omega⟩ : ℝ)))) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let T : unitInterval := u (Fin.last m)
  have hT1 : (T : ℝ) < 1 := hu1
  have hT0 : 0 < (T : ℝ) := lt_of_lt_of_le hu0 (hu_strict.monotone (Fin.zero_le _))
  let uNN : Fin (m + 1) → ℝ≥0 := fun j ↦ ⟨(u j : ℝ), (u j).property.1⟩
  have huNN0 : 0 < uNN 0 := NNReal.coe_pos.mp hu0
  have huNN_strict : StrictMono uNN := fun i j hij ↦ NNReal.coe_lt_coe.mp (hu_strict hij)
  let τ : Fin (m + 1) → unitInterval := fun j ↦
    ⟨(uNN j : ℝ) / (uNN (Fin.last m) : ℝ),
      ⟨div_nonneg (uNN j).coe_nonneg (uNN (Fin.last m)).coe_nonneg,
       (div_le_one hT0).mpr (NNReal.coe_le_coe.mpr (huNN_strict.monotone (Fin.le_last j)))⟩⟩
  let Ev_e : Set C(unitInterval, ℝ) :=
    {e | (∀ j : Fin (m + 1), e (u j) ∈ A_a j) ∧
      (∀ j : Fin m, r j < sInf (e '' Set.Icc (u j.castSucc) (u j.succ)))}
  have hEv_e_m : MeasurableSet Ev_e := by
    have hEq : Ev_e = (⋂ j : Fin (m + 1), (fun e : C(unitInterval, ℝ) ↦ e (u j)) ⁻¹' A_a j) ∩
        (⋂ j : Fin m, (fun e : C(unitInterval, ℝ) ↦
          sInf (e '' Set.Icc (u j.castSucc) (u j.succ))) ⁻¹' Set.Ioi (r j)) := by ext e; simp [Ev_e]
    rw [hEq]
    exact (MeasurableSet.iInter fun j ↦ (hA j).preimage (ContinuousMap.measurable_eval _)).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_Ioi.preimage (measurable_intervalMin _ _))
  let Ev_w : Set (Fin 3 → C(unitInterval, ℝ)) :=
    {w | (∀ j : Fin (m + 1), bessel3NormMap w (τ j) ∈ A_a j) ∧
      (∀ j : Fin m, r j < sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ)))}
  have hEv_w_m : MeasurableSet Ev_w := by
    have hEq : Ev_w = (⋂ j : Fin (m + 1), (fun w ↦ bessel3NormMap w (τ j)) ⁻¹' A_a j) ∩
        (⋂ j : Fin m, (fun w ↦ sInf (bessel3NormMap w '' Set.Icc (τ j.castSucc) (τ j.succ))) ⁻¹'
          Set.Ioi (r j)) := by ext w; simp [Ev_w]
    rw [hEq]
    exact (MeasurableSet.iInter fun j ↦ (hA j).preimage
        ((ContinuousMap.measurable_eval _).comp continuous_bessel3NormMap.measurable)).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_Ioi.preimage
        ((measurable_intervalMin _ _).comp continuous_bessel3NormMap.measurable))
  have hpre : bessel3NormMap ⁻¹' Ev_e = (fun w i ↦ resPath T (w i)) ⁻¹' Ev_w := by
    ext w
    have hpt : ∀ j : Fin (m + 1), bessel3NormMap (fun i ↦ resPath T (w i)) (τ j) =
        bessel3NormMap w (u j) := fun j ↦ by
      have harg : (⟨(τ j : ℝ) * (T : ℝ), ⟨mul_nonneg (τ j).property.1 T.property.1,
          by nlinarith [(τ j).property.1,
              (τ j).property.2, T.property.1, T.property.2]⟩⟩ : unitInterval) = u j := by
        ext; exact div_mul_cancel₀ _ hT0.ne'
      simp only [bessel3NormMap_apply, resPath_apply, harg]
    have himg : ∀ j : Fin m,
        bessel3NormMap (fun i ↦ resPath T (w i)) '' Set.Icc (τ j.castSucc) (τ j.succ) =
        bessel3NormMap w '' Set.Icc (u j.castSucc) (u j.succ) := fun j ↦ by
      ext y; constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        refine ⟨⟨(s : ℝ) * (T : ℝ), ⟨mul_nonneg s.property.1 T.property.1,
          by nlinarith [s.property.1, s.property.2, T.property.1, T.property.2]⟩⟩,
          ⟨?_, ?_⟩, by simp only [bessel3NormMap_apply, resPath_apply]⟩
        · change (u j.castSucc : ℝ) ≤ (s : ℝ) * (T : ℝ)
          exact (div_le_iff₀ hT0).mp hs1
        · change (s : ℝ) * (T : ℝ) ≤ (u j.succ : ℝ)
          exact (le_div_iff₀ hT0).mp hs2
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        have hmem : (t : ℝ) / (T : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg t.property.1 hT0.le, (div_le_one hT0).mpr
            (le_trans ht2 (hu_strict.monotone (Fin.le_last _)))⟩
        refine ⟨⟨(t : ℝ) / (T : ℝ), hmem⟩,
          ⟨div_le_div_of_nonneg_right ht1 hT0.le, div_le_div_of_nonneg_right ht2 hT0.le⟩, ?_⟩
        have harg : (⟨((t : ℝ) / (T : ℝ)) * (T : ℝ), ⟨mul_nonneg hmem.1 T.property.1,
            by nlinarith [hmem.1, hmem.2, T.property.1, T.property.2]⟩⟩ : unitInterval) = t := by
          ext; exact div_mul_cancel₀ _ hT0.ne'
        simp only [bessel3NormMap_apply, resPath_apply, harg]
    simp only [Set.mem_preimage, Ev_e, Ev_w, Set.mem_ofPred_eq, hpt, himg]
  have hm_res : Measurable (fun (w : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ resPath T (w i)) :=
    measurable_pi_iff.mpr fun i ↦ (continuous_resPath T).measurable.comp (measurable_pi_apply i)
  change (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) Ev_e = _
  rw [coe_stdBrownianExcursionMeasure,
    Measure.map_apply continuous_bessel3NormMap.measurable hEv_e_m,
    hpre, ← Measure.map_apply hm_res hEv_w_m, map_resPath_stdBridgeTripleMeasure hT0 hT1,
    withDensity_apply _ hEv_w_m]
  let F : ℝ → ℝ≥0∞ := fun b ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi) / b) * levyHitDensity b (1 - (T : ℝ)))
  have hF_m : Measurable F := by
    have hEq : F = fun b ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi) / b) *
        ((b / Real.sqrt (2 * Real.pi * (1 - (T : ℝ)) ^ 3)) *
          Real.exp (-b ^ 2 / (2 * (1 - (T : ℝ)))))) :=
      funext fun b ↦ by simp only [F, levyHitDensity_of_pos b (sub_pos.mpr hT1)]
    rw [hEq]; fun_prop
  have hEq_int : ∫⁻ w in Ev_w,
        (∏ i : Fin 3, ENNReal.ofReal
          (Real.sqrt (2 * Real.pi) * heatGaussDensity (1 - (T : ℝ)) (w i 1)))
        ∂(wiener3PathLaw (uNN (Fin.last m))) =
      ∫⁻ w in Ev_w, F (bessel3NormMap w 1) ∂(wiener3PathLaw (uNN (Fin.last m))) := by
    refine setLIntegral_congr_fun hEv_w_m fun w hw ↦ ?_
    have hτ_last : τ (Fin.last m) = 1 := by ext; exact div_self hT0.ne'
    have hpos : 0 < ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i 1)‖ := by
      rw [← bessel3NormMap_eq_norm_toLp, ← hτ_last]; exact hApos (Fin.last m) (hw.1 (Fin.last m))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
        (heatGaussDensity_nonneg _ _)),
      prod_sqrt_two_pi_mul_heatGaussDensity (sub_pos.mpr hT1) _ hpos,
      ← bessel3NormMap_eq_norm_toLp]
  rw [show ⟨(T : ℝ), T.property.1⟩ = uNN (Fin.last m) from rfl, hEq_int,
    lintegral_wiener3PathLaw_eval_and_intervalMin_gt m uNN huNN0 huNN_strict
      A_a hA hApos r hr F hF_m]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : (∀ j : Fin (m + 1), a j ∈ A_a j) ∧
      (∀ j : Fin m, r j < a j.castSucc ∧ r j < a j.succ)
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
    have hlast_pos : 0 < a (Fin.last m) := hApos (Fin.last m) (ha.1 (Fin.last m))
    have h0_pos : 0 < a 0 := hApos 0 (ha.1 0)
    have hprod_nn : 0 ≤ ∏ j : Fin m,
        (heatGaussDensity ((uNN j.succ : ℝ) - (uNN j.castSucc : ℝ)) (a j.succ - a j.castSucc) -
         heatGaussDensity ((uNN j.succ : ℝ) - (uNN j.castSucc : ℝ))
           (a j.castSucc + a j.succ - 2 * r j)) :=
      Finset.prod_nonneg fun j _ ↦ heatGaussDensity_sub_nonneg
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr (huNN_strict (Fin.castSucc_lt_succ (i := j)))))
        (ha.2 j).1.le (ha.2 j).2.le
    dsimp only [F]
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity)
      (levyHitDensity_nonneg h0_pos.le _)) hprod_nn)]
    congr 1
    have h0_idx : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
    have hlast_idx : (⟨m.succ - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext; simp
    have hprod_idx : (∏ j : Fin m,
        (heatGaussDensity ((uNN j.succ : ℝ) - (uNN j.castSucc : ℝ)) (a j.succ - a j.castSucc) -
         heatGaussDensity ((uNN j.succ : ℝ) - (uNN j.castSucc : ℝ))
           (a j.castSucc + a j.succ - 2 * r j))) =
        ∏ j : Fin m,
        (heatGaussDensity ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
            (a ⟨j.val + 1, by omega⟩ - a ⟨j.val, by omega⟩) -
         heatGaussDensity ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
            (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * r j)) :=
      Finset.prod_congr rfl fun j _ ↦ rfl
    rw [h0_idx, hlast_idx, hprod_idx]
    simp only [uNN, T]
    have hcanc : 2 * a (Fin.last m) * (Real.sqrt (2 * Real.pi) / a (Fin.last m)) =
        2 * Real.sqrt (2 * Real.pi) := by field_simp [hlast_pos.ne']
    let P : ℝ := ∏ j : Fin m,
      (heatGaussDensity ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
          (a ⟨j.val + 1, by omega⟩ - a ⟨j.val, by omega⟩) -
       heatGaussDensity ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
          (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * r j))
    change 2 * a (Fin.last m) * levyHitDensity (a 0) (u 0 : ℝ) * P *
        (Real.sqrt (2 * Real.pi) / a (Fin.last m) *
          levyHitDensity (a (Fin.last m)) (1 - (u (Fin.last m) : ℝ))) =
      2 * Real.sqrt (2 * Real.pi) * levyHitDensity (a 0) (u 0 : ℝ) * P *
        levyHitDensity (a (Fin.last m)) (1 - (u (Fin.last m) : ℝ))
    calc 2 * a (Fin.last m) * levyHitDensity (a 0) (u 0 : ℝ) * P *
            (Real.sqrt (2 * Real.pi) / a (Fin.last m) *
              levyHitDensity (a (Fin.last m)) (1 - (u (Fin.last m) : ℝ)))
        = (2 * a (Fin.last m) * (Real.sqrt (2 * Real.pi) / a (Fin.last m))) *
            levyHitDensity (a 0) (u 0 : ℝ) * P *
            levyHitDensity (a (Fin.last m)) (1 - (u (Fin.last m) : ℝ)) := by ring
      _ = 2 * Real.sqrt (2 * Real.pi) * levyHitDensity (a 0) (u 0 : ℝ) * P *
            levyHitDensity (a (Fin.last m)) (1 - (u (Fin.last m) : ℝ)) := by rw [hcanc]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]

/-- **Joint density of finite-dimensional evaluations and interval minima** of the standard
Brownian excursion at times `0 < u 0 < ... < u ⟨k - 1, _⟩ < 1`:
on the positive chamber `0 < a j` and `0 < r j < min (a j) (a (j + 1))`, the density equals
`2 √(2 π) · 2^(k - 1) · f_{a_0}(u_0) · (∏ f_{a_j + a_{j+1} - 2 r_j}(u_{j+1} - u_j))`
multiplied by `f_{a_{k-1}}(1 - u_{k-1})`,
and `0` outside. -/
def excursionSkeletonDensity {k : ℕ} (hk : 0 < k) (u : Fin k → ℝ)
    (a : Fin k → ℝ) (r : Fin (k - 1) → ℝ) : ℝ :=
  if (∀ j : Fin k, 0 < a j) ∧
      (∀ j : Fin (k - 1),
        0 < r j ∧ r j < a ⟨j.val, by omega⟩ ∧ r j < a ⟨j.val + 1, by omega⟩) then
    2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (k - 1) *
      levyHitDensity (a ⟨0, hk⟩) (u ⟨0, hk⟩) *
      (∏ j : Fin (k - 1),
        levyHitDensity (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * r j)
          (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) *
      levyHitDensity (a ⟨k - 1, by omega⟩) (1 - u ⟨k - 1, by omega⟩)
  else 0

/-- Definitional expansion of `excursionSkeletonDensity`. -/
theorem excursionSkeletonDensity_def {k : ℕ} (hk : 0 < k) (u : Fin k → ℝ)
    (a : Fin k → ℝ) (r : Fin (k - 1) → ℝ) :
    excursionSkeletonDensity hk u a r =
      if (∀ j : Fin k, 0 < a j) ∧
          (∀ j : Fin (k - 1),
            0 < r j ∧ r j < a ⟨j.val, by omega⟩ ∧ r j < a ⟨j.val + 1, by omega⟩) then
        2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (k - 1) *
          levyHitDensity (a ⟨0, hk⟩) (u ⟨0, hk⟩) *
          (∏ j : Fin (k - 1),
            levyHitDensity (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * r j)
              (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) *
          levyHitDensity (a ⟨k - 1, by omega⟩) (1 - u ⟨k - 1, by omega⟩)
      else 0 := by rfl

/-- Nonnegativity of `excursionSkeletonDensity`. -/
theorem excursionSkeletonDensity_nonneg {k : ℕ} (hk : 0 < k) (u : Fin k → ℝ)
    (a : Fin k → ℝ) (r : Fin (k - 1) → ℝ) :
    0 ≤ excursionSkeletonDensity hk u a r := by
  rw [excursionSkeletonDensity_def]
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (levyHitDensity_nonneg (h.1 _).le _))
      (Finset.prod_nonneg fun j _ ↦ levyHitDensity_nonneg (by linarith [(h.2 j).2.1,
        (h.2 j).2.2]) _))
      (levyHitDensity_nonneg (h.1 _).le _)
  · exact le_rfl

/-- Joint measurability of `excursionSkeletonDensity`. -/
theorem measurable_excursionSkeletonDensity {k : ℕ} (hk : 0 < k) (u : Fin k → ℝ) :
    Measurable (fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦
      excursionSkeletonDensity hk u ar.1 ar.2) := by
  have hm_levy : ∀ (t : ℝ), Measurable (fun z : ℝ ↦ levyHitDensity z t) := fun t ↦ by
    by_cases ht : 0 < t
    · rw [show (fun z : ℝ ↦ levyHitDensity z t) =
          fun z ↦ (z / Real.sqrt (2 * Real.pi * t ^ 3)) * Real.exp (-z ^ 2 / (2 * t)) from
          funext fun z ↦ levyHitDensity_of_pos z ht]; fun_prop
    · rw [show (fun z : ℝ ↦ levyHitDensity z t) = fun _ ↦ 0 from
          funext fun z ↦ levyHitDensity_of_nonpos z (not_lt.mp ht)]; exact measurable_const
  let P : Set ((Fin k → ℝ) × (Fin (k - 1) → ℝ)) :=
    {ar | (∀ j : Fin k, 0 < ar.1 j) ∧
      (∀ j : Fin (k - 1), 0 < ar.2 j ∧ ar.2 j < ar.1 ⟨j.val, by omega⟩ ∧
        ar.2 j < ar.1 ⟨j.val + 1, by omega⟩)}
  have hP_m : MeasurableSet P := by
    have hEq : P = (⋂ j : Fin k, (fun ar : (Fin k → ℝ) × (Fin (k - 1) →
      ℝ) ↦ ar.1 j) ⁻¹' Set.Ioi 0) ∩
        (⋂ j : Fin (k - 1),
          ((fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦ ar.2 j) ⁻¹' Set.Ioi 0) ∩
          ((fun ar : (Fin k → ℝ) × (Fin (k - 1) →
            ℝ) ↦ ar.1 ⟨j.val, by omega⟩ - ar.2 j) ⁻¹' Set.Ioi 0) ∩
          ((fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦ ar.1 ⟨j.val + 1, by omega⟩ - ar.2 j) ⁻¹'
            Set.Ioi 0)) := by
      ext ar; simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Ioi, sub_pos, and_assoc]
    rw [hEq]
    refine (MeasurableSet.iInter fun j ↦ measurableSet_Ioi.preimage
      ((measurable_pi_apply j).comp measurable_fst)).inter
      (MeasurableSet.iInter fun j ↦ ((measurableSet_Ioi.preimage
        ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_Ioi.preimage (((measurable_pi_apply (⟨j.val, by omega⟩ : Fin k)).comp
          measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd)))).inter
        (measurableSet_Ioi.preimage (((measurable_pi_apply (⟨j.val + 1, by omega⟩ : Fin k)).comp
          measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd))))
  have hm_body : Measurable (fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦
      2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (k - 1) *
        levyHitDensity (ar.1 ⟨0, hk⟩) (u ⟨0, hk⟩) *
        (∏ j : Fin (k - 1),
          levyHitDensity (ar.1 ⟨j.val, by omega⟩ + ar.1 ⟨j.val + 1, by omega⟩ - 2 * ar.2 j)
            (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) *
        levyHitDensity (ar.1 ⟨k - 1, by omega⟩) (1 - u ⟨k - 1, by omega⟩)) := by
    have hm1 : Measurable (fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦
        2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (k - 1) *
          levyHitDensity (ar.1 ⟨0, hk⟩) (u ⟨0, hk⟩)) :=
      measurable_const.mul ((hm_levy _).comp
        ((measurable_pi_apply (⟨0, hk⟩ : Fin k)).comp measurable_fst))
    have hm2 : Measurable (fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦
        ∏ j : Fin (k - 1),
          levyHitDensity (ar.1 ⟨j.val, by omega⟩ + ar.1 ⟨j.val + 1, by omega⟩ - 2 * ar.2 j)
            (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hm_levy _).comp
        ((((measurable_pi_apply (⟨j.val, by omega⟩ : Fin k)).comp measurable_fst).add
          ((measurable_pi_apply (⟨j.val + 1, by omega⟩ : Fin k)).comp measurable_fst)).sub
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))
    have hm3 : Measurable (fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦
        levyHitDensity (ar.1 ⟨k - 1, by omega⟩) (1 - u ⟨k - 1, by omega⟩)) :=
      (hm_levy _).comp ((measurable_pi_apply (⟨k - 1, by omega⟩ : Fin k)).comp measurable_fst)
    exact (hm1.mul hm2).mul hm3
  exact Measurable.ite hP_m hm_body measurable_const

/-- One-point sanity check: for `k = 1`, `excursionSkeletonDensity` reduces to the scaled
Maxwell–Boltzmann (`chiPDFReal 3 √(t * (1 - t))`) density of `e(t)`. -/
theorem excursionSkeletonDensity_one_eq_chiPDFReal {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (a : Fin 1 → ℝ) (r : Fin 0 → ℝ) :
    excursionSkeletonDensity (k := 1) zero_lt_one (fun _ ↦ t) a r =
      chiPDFReal 3 (Real.sqrt (t * (1 - t))) (a 0) := by
  have hs_pos : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  rw [excursionSkeletonDensity_def]
  by_cases ha : 0 < a 0
  · have hcond : (∀ j : Fin 1, 0 < a j) ∧
        (∀ j : Fin (1 - 1), 0 < r j ∧ r j < a ⟨j.val, by omega⟩ ∧ r j < a ⟨j.val + 1, by omega⟩) :=
      ⟨Fin.forall_fin_one.mpr ha, fun j ↦ j.elim0⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Fin.prod_univ_zero, mul_one,
      show (⟨0, zero_lt_one⟩ : Fin 1) = 0 from rfl,
      show (2 : ℝ) ^ (1 - 1) = 1 by norm_num, mul_one,
      levyHitDensity_of_pos _ ht0, levyHitDensity_of_pos _ (sub_pos.mpr ht1),
      chiPDFReal_of_pos (by norm_num) hs_pos ha]
    have hGamma : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have h2pow : (2 : ℝ) ^ (1 - (3 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [show (1 - (3 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        ← Real.sqrt_eq_rpow]
    have hsq1 : Real.sqrt (2 * Real.pi * t ^ 3) =
        Real.sqrt (2 * Real.pi) * Real.sqrt t * t := by
      rw [Real.sqrt_mul (by positivity), show t ^ 3 = t * t ^ 2 by ring,
        Real.sqrt_mul ht0.le, Real.sqrt_sq ht0.le]; ring
    have hsq2 : Real.sqrt (2 * Real.pi * (1 - t) ^ 3) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (1 - t) * (1 - t) := by
      rw [Real.sqrt_mul (by positivity), show (1 - t) ^ 3 = (1 - t) * (1 - t) ^ 2 by ring,
        Real.sqrt_mul (sub_pos.mpr ht1).le, Real.sqrt_sq (sub_pos.mpr ht1).le]; ring
    have hsq3 : Real.sqrt (t * (1 - t)) = Real.sqrt t * Real.sqrt (1 - t) :=
      Real.sqrt_mul ht0.le (1 - t)
    have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    have hexp : Real.exp (-(a 0) ^ 2 / (2 * t)) * Real.exp (-(a 0) ^ 2 / (2 * (1 - t))) =
        Real.exp (-(a 0 / Real.sqrt (t * (1 - t))) ^ 2 / 2) := by
      rw [← Real.exp_add, div_pow, Real.sq_sqrt (mul_pos ht0 (sub_pos.mpr ht1)).le]
      congr 1; field_simp [ht0.ne', (sub_pos.mpr ht1).ne']; ring
    rw [hGamma, h2pow, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow,
      Real.sq_sqrt (mul_pos ht0 (sub_pos.mpr ht1)).le, hsq1, hsq2, hsq3, h2pi]
    calc 2 * (Real.sqrt 2 * Real.sqrt Real.pi) *
          (a 0 / (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt t * t) *
            Real.exp (-(a 0) ^ 2 / (2 * t))) *
          (a 0 / (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (1 - t) * (1 - t)) *
            Real.exp (-(a 0) ^ 2 / (2 * (1 - t))))
        = (2 * (Real.sqrt 2 * Real.sqrt Real.pi) *
            (a 0 / (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt t * t)) *
            (a 0 / (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (1 - t) * (1 - t)))) *
          (Real.exp (-(a 0) ^ 2 / (2 * t)) * Real.exp (-(a 0) ^ 2 / (2 * (1 - t)))) := by ring
      _ = (Real.sqrt 2)⁻¹ / (1 / 2 * Real.sqrt Real.pi) * ((a 0) ^ 2 / (t * (1 - t))) *
            Real.exp (-((a 0) ^ 2 / (t * (1 - t))) / 2) /
            (Real.sqrt t * Real.sqrt (1 - t)) := by
          rw [hexp, hsq3, div_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (sub_pos.mpr ht1).le]
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
            (Real.sqrt_pos.mpr ht0).ne', (Real.sqrt_pos.mpr (sub_pos.mpr ht1)).ne',
            ht0.ne', (sub_pos.mpr ht1).ne']
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h.1 0) ha),
      chiPDFReal_of_nonpos (not_lt.mp ha)]

/-- **Joint Lebesgue density of finite-dimensional evaluations and interval minima** under
`stdBrownianExcursionMeasure`: for `k ≥ 1` and strictly increasing interior times
`0 < u 0 < ... < u ⟨k - 1, _⟩ < 1`, the pushforward of `stdBrownianExcursionMeasure` under
`e ↦ (fun j ↦ e (u j), fun j ↦ sInf (e '' Set.Icc (u j) (u (j + 1))))` equals
`volume.withDensity` against `ENNReal.ofReal (excursionSkeletonDensity hk (fun j ↦ (u j : ℝ)) ...)`.
-/
theorem map_eval_intervalMin_stdBrownianExcursionMeasure {k : ℕ} (hk : 0 < k)
    {u : Fin k → unitInterval} (hu0 : 0 < (u ⟨0, hk⟩ : ℝ))
    (hu_strict : StrictMono u) (hu1 : (u ⟨k - 1, by omega⟩ : ℝ) < 1) :
    (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)).map
        (fun e : C(unitInterval, ℝ) ↦
          (fun j : Fin k ↦ e (u j),
           fun j : Fin (k - 1) ↦
             sInf (e '' Set.Icc (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩)))) =
      volume.withDensity (fun ar : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦
        ENNReal.ofReal (excursionSkeletonDensity hk (fun j ↦ (u j : ℝ)) ar.1 ar.2)) := by
  let Φ : C(unitInterval, ℝ) → (Fin k → ℝ) × (Fin (k - 1) → ℝ) := fun e ↦
    (fun j ↦ e (u j), fun j ↦ sInf (e '' Set.Icc (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩)))
  have hΦ_m : Measurable Φ :=
    (measurable_pi_iff.mpr fun j ↦ ContinuousMap.measurable_eval (u j)).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_intervalMin _ _)
  let μ : Measure ((Fin k → ℝ) × (Fin (k - 1) → ℝ)) :=
    (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)).map Φ
  let dens : (Fin k → ℝ) × (Fin (k - 1) → ℝ) → ℝ≥0∞ := fun ar ↦
    ENNReal.ofReal (excursionSkeletonDensity hk (fun j ↦ (u j : ℝ)) ar.1 ar.2)
  have hdens_m : Measurable dens :=
    ENNReal.measurable_ofReal.comp (measurable_excursionSkeletonDensity hk _)
  let ν : Measure ((Fin k → ℝ) × (Fin (k - 1) → ℝ)) := volume.withDensity dens
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hΦ_m.aemeasurable).mpr inferInstance
  have hpos_box : ∀ (c : Fin k → ℝ) (d : Fin (k - 1) → ℝ),
      (∀ j, 0 < c j) → (∀ j, 0 < d j) →
      μ (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) =
      ν (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) := by
    intro c d hc hd
    have hS1 : MeasurableSet (Set.univ.pi (fun j : Fin k ↦ Set.Ioi (c j))) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hS2 : MeasurableSet (Set.univ.pi (fun j : Fin (k - 1) ↦ Set.Ioi (d j))) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hbox_m : MeasurableSet (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ
        Set.univ.pi (fun j ↦ Set.Ioi (d j))) := hS1.prod hS2
    have hμ_eq : μ (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) =
        (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ))
          {e | (∀ j : Fin k, e (u j) ∈ Set.Ioi (c j)) ∧
            (∀ j : Fin (k - 1), d j < sInf (e '' Set.Icc (u ⟨j.val, by omega⟩) (u ⟨j.val +
              1, by omega⟩)))} := by
      rw [Measure.map_apply hΦ_m hbox_m]; congr 1; ext e; simp [Φ]
    rw [hμ_eq, measure_eval_and_intervalMin_gt_stdBrownianExcursionMeasure hk hu0 hu_strict hu1
        (fun _ ↦ measurableSet_Ioi) (fun j _ hx ↦ (hc j).trans hx) hd,
      withDensity_apply _ hbox_m, ← lintegral_indicator hbox_m,
      Measure.volume_eq_prod, lintegral_prod _ (hdens_m.indicator hbox_m).aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : (∀ j : Fin k, a j ∈ Set.Ioi (c j)) ∧
        (∀ j : Fin (k - 1), d j < a ⟨j.val, by omega⟩ ∧ d j < a ⟨j.val + 1, by omega⟩)
    · rw [Set.indicator_of_mem ha]
      have ha_pos : ∀ j : Fin k, 0 < a j := fun j ↦ (hc j).trans (ha.1 j)
      have hconst_nn : 0 ≤ 2 * Real.sqrt (2 * Real.pi) *
          levyHitDensity (a ⟨0, hk⟩) (u ⟨0, hk⟩ : ℝ) *
          levyHitDensity (a ⟨k - 1, by omega⟩) (1 - (u ⟨k - 1, by omega⟩ : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) (levyHitDensity_nonneg (ha_pos _).le _))
          (levyHitDensity_nonneg (ha_pos _).le _)
      let g_j : Fin (k - 1) → ℝ → ℝ≥0∞ := fun j rj ↦
        (Set.Ioo (d j) (min (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩))).indicator
          (fun rj ↦ ENNReal.ofReal (2 * levyHitDensity
            (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj)
            ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ)))) rj
      have hfactor : ∀ r : Fin (k - 1) → ℝ,
          (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))).indicator
            dens (a, r) =
          ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) *
              levyHitDensity (a ⟨0, hk⟩) (u ⟨0, hk⟩ : ℝ) *
              levyHitDensity (a ⟨k - 1, by omega⟩) (1 - (u ⟨k - 1, by omega⟩ : ℝ))) *
            ∏ j : Fin (k - 1), g_j j (r j) := fun r ↦ by
        by_cases hr_in : ∀ j : Fin (k - 1),
            r j ∈ Set.Ioo (d j) (min (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩))
        · have hbox : (a, r) ∈ Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ
              Set.univ.pi (fun j ↦ Set.Ioi (d j)) :=
            ⟨fun j _ ↦ ha.1 j, fun j _ ↦ (hr_in j).1⟩
          have hch : (∀ j : Fin k, 0 < a j) ∧
              (∀ j : Fin (k - 1), 0 < r j ∧ r j < a ⟨j.val, by omega⟩ ∧
                r j < a ⟨j.val + 1, by omega⟩) :=
            ⟨ha_pos, fun j ↦ ⟨(hd j).trans (hr_in j).1, (lt_min_iff.mp (hr_in j).2).1,
              (lt_min_iff.mp (hr_in j).2).2⟩⟩
          rw [Set.indicator_of_mem hbox]
          dsimp only [dens]
          rw [excursionSkeletonDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hch h)]
          have hg_eq : ∏ j : Fin (k - 1), g_j j (r j) =
              ∏ j : Fin (k - 1), ENNReal.ofReal (2 * levyHitDensity
                (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * r j)
                ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))) :=
            Finset.prod_congr rfl fun j _ ↦ Set.indicator_of_mem (hr_in j) _
          rw [hg_eq, ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg zero_le_two
              (levyHitDensity_nonneg (by linarith [(hch.2 j).2.1, (hch.2 j).2.2]) _)),
            ← ENNReal.ofReal_mul hconst_nn, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          congr 1; ring
        · obtain ⟨j₀, hj₀⟩ := not_forall.mp hr_in
          have hprod0 : ∏ j : Fin (k - 1), g_j j (r j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g_j, Set.indicator_of_notMem hj₀])
          rw [hprod0, mul_zero]
          by_cases hbox : (a, r) ∈ Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ
              Set.univ.pi (fun j ↦ Set.Ioi (d j))
          · rw [Set.indicator_of_mem hbox]
            dsimp only [dens]
            rw [excursionSkeletonDensity_def, ite_eq_right_iff.mpr (fun hch ↦
              absurd ⟨hbox.2 j₀ trivial, lt_min (hch.2 j₀).2.1 (hch.2 j₀).2.2⟩ hj₀),
              ENNReal.ofReal_zero]
          · rw [Set.indicator_of_notMem hbox]
      simp_rw [hfactor]
      have hgm : ∀ j, Measurable (g_j j) := fun j ↦ by
        have hdt : 0 < (u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ) :=
          sub_pos.mpr (hu_strict (by simp [Fin.lt_def]))
        have hEq : (fun rj : ℝ ↦ 2 * levyHitDensity
            (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj)
            ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))) =
            fun rj ↦ 2 * (((a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj) /
              Real.sqrt (2 * Real.pi * ((u ⟨j.val +
                1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ)) ^ 3)) *
              Real.exp (-(a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj) ^ 2 /
                (2 * ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))))) :=
          funext fun rj ↦ by rw [levyHitDensity_of_pos _ hdt]
        exact (ENNReal.measurable_ofReal.comp (by rw [hEq]; fun_prop)).indicator measurableSet_Ioo
      have hgm_prod : Measurable (fun r : Fin (k - 1) → ℝ ↦ ∏ j, g_j j (r j)) :=
        Finset.measurable_prod Finset.univ fun j _ ↦ (hgm j).comp (measurable_pi_apply j)
      rw [lintegral_const_mul _ hgm_prod,
        show (volume : Measure (Fin (k - 1) →
          ℝ)) = Measure.pi (fun _ : Fin (k - 1) ↦ volume) from rfl,
        TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (k - 1) ↦ (volume : Measure ℝ)) hgm]
      have h1d : ∀ j : Fin (k - 1), ∫⁻ rj : ℝ, g_j j rj =
          ENNReal.ofReal (heatGaussDensity ((u ⟨j.val +
            1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
              (a ⟨j.val + 1, by omega⟩ - a ⟨j.val, by omega⟩) -
            heatGaussDensity ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))
              (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * d j)) := fun j ↦ by
        have hdt : 0 < (u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ) :=
          sub_pos.mpr (hu_strict (by simp [Fin.lt_def]))
        have hd_le : d j ≤ min (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩) :=
          le_min (ha.2 j).1.le (ha.2 j).2.le
        have hnn : ∀ rj ∈ Set.Ioo (d j) (min (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩)),
            0 ≤ 2 * levyHitDensity (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj)
              ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ)) := fun rj hrj ↦
          mul_nonneg zero_le_two (levyHitDensity_nonneg
            (by linarith [(lt_min_iff.mp hrj.2).1, (lt_min_iff.mp hrj.2).2]) _)
        have hcont : ContinuousOn (fun rj : ℝ ↦ 2 * levyHitDensity
            (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj)
            ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ)))
            (Set.Icc (d j) (min (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩))) := by
          have hEq : (fun rj : ℝ ↦ 2 * levyHitDensity
              (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj)
              ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))) =
              fun rj ↦ 2 * (((a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj) /
                Real.sqrt (2 * Real.pi * ((u ⟨j.val +
                  1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ)) ^ 3)) *
                Real.exp (-(a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj) ^ 2 /
                  (2 * ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ))))) :=
            funext fun rj ↦ by rw [levyHitDensity_of_pos _ hdt]
          rw [hEq]; exact Continuous.continuousOn (by fun_prop)
        have hint : IntegrableOn (fun rj : ℝ ↦ 2 * levyHitDensity
            (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * rj)
            ((u ⟨j.val + 1, by omega⟩ : ℝ) - (u ⟨j.val, by omega⟩ : ℝ)))
            (Set.Ioo (d j) (min (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩))) :=
          (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        rw [lintegral_indicator measurableSet_Ioo,
          ← ofReal_integral_eq_lintegral_ofReal hint
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn)),
          integral_two_mul_levyHitDensity_eq_heatGauss_sub hdt (ha_pos _) (ha_pos _) hd_le]
      simp_rw [h1d]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ heatGaussDensity_sub_nonneg
          (sub_pos.mpr (hu_strict (by simp [Fin.lt_def]))) (ha.2 j).1.le (ha.2 j).2.le),
        ← ENNReal.ofReal_mul hconst_nn]
      congr 1; ring
    · rw [Set.indicator_of_notMem ha]
      symm
      refine (lintegral_congr fun r ↦ ?_).trans lintegral_zero
      by_cases hbox : (a, r) ∈ Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ
          Set.univ.pi (fun j ↦ Set.Ioi (d j))
      · rw [Set.indicator_of_mem hbox]
        dsimp only [dens]
        rw [excursionSkeletonDensity_def, ite_eq_right_iff.mpr (fun hch ↦ absurd
          ⟨fun j ↦ hbox.1 j trivial, fun j ↦
            ⟨(hbox.2 j trivial).trans (hch.2 j).2.1, (hbox.2 j trivial).trans (hch.2 j).2.2⟩⟩ ha),
          ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hbox]
  let Pos : Set ((Fin k → ℝ) × (Fin (k - 1) → ℝ)) :=
    Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) ×ˢ
      Set.univ.pi (fun _ : Fin (k - 1) ↦ Set.Ioi (0 : ℝ))
  have hPos_m : MeasurableSet Pos :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).prod
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
  have hpos_supp_μ : μ Pos = 1 := by
    rw [Measure.map_apply hΦ_m hPos_m]
    have h0le : ∀ j : Fin k, (⟨0, hk⟩ : Fin k) ≤ j := fun j ↦ Nat.zero_le j.val
    have hleLast : ∀ j : Fin k, j ≤ ⟨k - 1, by omega⟩ := fun j ↦ Nat.le_sub_one_of_lt j.isLt
    have hae : ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
        e ∈ Φ ⁻¹' Pos := by
      filter_upwards [ae_forall_Icc_pos_stdBrownianExcursionMeasure hu0
        (hu_strict.monotone (h0le ⟨k - 1, by omega⟩)) hu1] with e he
      refine ⟨fun j _ ↦ he (u j) ⟨hu_strict.monotone (h0le j), hu_strict.monotone (hleLast j)⟩,
        fun j _ ↦ ?_⟩
      exact (sInf_image_Icc_gt_iff (hu_strict.monotone (by simp [Fin.le_def])) 0).mpr fun s hs ↦
        he s ⟨le_trans (hu_strict.monotone (h0le _)) hs.1,
          le_trans hs.2 (hu_strict.monotone (hleLast _))⟩
    exact (prob_compl_eq_zero_iff (hPos_m.preimage hΦ_m)).mp (ae_iff.mp hae)
  have hpos_box_nn : ∀ (c : Fin k → ℝ) (d : Fin (k - 1) → ℝ),
      (∀ j, 0 ≤ c j) → (∀ j, 0 ≤ d j) →
      μ (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) =
      ν (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) := by
    intro c d hc hd
    let B : ℕ → Set ((Fin k → ℝ) × (Fin (k - 1) → ℝ)) := fun n ↦
      Set.univ.pi (fun j ↦ Set.Ioi (c j + 1 / (n + 1 : ℝ))) ×ˢ
      Set.univ.pi (fun j ↦ Set.Ioi (d j + 1 / (n + 1 : ℝ)))
    have hB_mono : Monotone B := fun m n hmn ↦
      Set.prod_mono (Set.pi_mono fun j _ ↦ Set.Ioi_subset_Ioi (by gcongr))
        (Set.pi_mono fun j _ ↦ Set.Ioi_subset_Ioi (by gcongr))
    have hB_union : (⋃ n, B n) =
        Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j)) := by
      ext ⟨a, r⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ_pi, Set.mem_Ioi, B]
      constructor
      · rintro ⟨n, h1, h2⟩
        exact ⟨fun j ↦ lt_trans (lt_add_of_pos_right _ (by positivity)) (h1 j),
          fun j ↦ lt_trans (lt_add_of_pos_right _ (by positivity)) (h2 j)⟩
      · rintro ⟨h1, h2⟩
        have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hev1 : ∀ᶠ n : ℕ in atTop, ∀ j : Fin k, c j + 1 / (n + 1 : ℝ) < a j :=
          eventually_all.mpr fun j ↦ by
            have := htend.eventually (Iio_mem_nhds (sub_pos.mpr (h1 j)))
            filter_upwards [this] with n hn; linarith
        have hev2 : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (k - 1), d j + 1 / (n + 1 : ℝ) < r j :=
          eventually_all.mpr fun j ↦ by
            have := htend.eventually (Iio_mem_nhds (sub_pos.mpr (h2 j)))
            filter_upwards [this] with n hn; linarith
        obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
        exact ⟨n, hn1, hn2⟩
    rw [← hB_union, hB_mono.measure_iUnion, hB_mono.measure_iUnion]
    exact iSup_congr fun n ↦ hpos_box _ _
      (fun j ↦ add_pos_of_nonneg_of_pos (hc j) (by positivity))
      (fun j ↦ add_pos_of_nonneg_of_pos (hd j) (by positivity))
  have hν_supp : ∀ S : Set ((Fin k → ℝ) × (Fin (k - 1) → ℝ)), MeasurableSet S →
      ν S = ν (S ∩ Pos) := fun S hS ↦ by
    rw [withDensity_apply _ hS, withDensity_apply _ (hS.inter hPos_m),
      ← lintegral_indicator hS, ← lintegral_indicator (hS.inter hPos_m)]
    refine lintegral_congr fun ar ↦ ?_
    by_cases h1 : ar ∈ S
    · by_cases h2 : ar ∈ Pos
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ar ∈ S ∩ Pos from ⟨h1, h2⟩)]
      · rw [Set.indicator_of_mem h1,
        Set.indicator_of_notMem (show ar ∉ S ∩ Pos from fun h ↦ h2 h.2)]
        dsimp only [dens]
        rw [excursionSkeletonDensity_def, ite_eq_right_iff.mpr (fun hch ↦ absurd
          (show ar ∈ Pos from ⟨fun j _ ↦ hch.1 j, fun j _ ↦ (hch.2 j).1⟩) h2),
          ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem h1,
      Set.indicator_of_notMem (show ar ∉ S ∩ Pos from fun h ↦ h1 h.1)]
  have hμ_supp : ∀ S : Set ((Fin k → ℝ) × (Fin (k - 1) → ℝ)), MeasurableSet S →
      μ S = μ (S ∩ Pos) := fun S hS ↦ by
    have hcompl0 : μ Posᶜ = 0 := (prob_compl_eq_zero_iff hPos_m).mpr hpos_supp_μ
    rw [← measure_inter_add_sdiff S hPos_m,
      measure_mono_null (Set.sdiff_subset_compl S Pos) hcompl0, add_zero]
  have hall_box : ∀ (c : Fin k → ℝ) (d : Fin (k - 1) → ℝ),
      μ (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) =
      ν (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) := by
    intro c d
    have hbox_m : MeasurableSet (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ
        Set.univ.pi (fun j ↦ Set.Ioi (d j))) :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).prod
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    have hinter :
        (Set.univ.pi (fun j ↦ Set.Ioi (c j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (d j))) ∩ Pos =
        Set.univ.pi (fun j ↦ Set.Ioi (max (c j) 0)) ×ˢ
          Set.univ.pi (fun j ↦ Set.Ioi (max (d j) 0)) := by
      ext ⟨a, r⟩
      simp only [Pos, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_Ioi, max_lt_iff,
        forall_and]
      tauto
    rw [hμ_supp _ hbox_m, hν_supp _ hbox_m, hinter]
    exact hpos_box_nn _ _ (fun j ↦ le_max_right _ _) (fun j ↦ le_max_right _ _)
  have hν_univ : μ Set.univ = ν Set.univ := by
    rw [hμ_supp _ MeasurableSet.univ, hν_supp _ MeasurableSet.univ, Set.univ_inter]
    exact hpos_box_nn _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  let C : Set (Set ((Fin k → ℝ) × (Fin (k - 1) → ℝ))) :=
    Set.range fun p : (Fin k → ℝ) × (Fin (k - 1) → ℝ) ↦
      Set.univ.pi (fun j ↦ Set.Ioi (p.1 j)) ×ˢ Set.univ.pi (fun j ↦ Set.Ioi (p.2 j))
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨⟨c₁, d₁⟩, rfl⟩ _ ⟨⟨c₂, d₂⟩, rfl⟩ _
    refine ⟨(fun j ↦ max (c₁ j) (c₂ j), fun j ↦ max (d₁ j) (d₂ j)), ?_⟩
    ext ⟨a, r⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_Ioi, max_lt_iff,
      forall_and]
    tauto
  have hC_gen : (inferInstance : MeasurableSpace ((Fin k → ℝ) × (Fin (k - 1) → ℝ))) =
      MeasurableSpace.generateFrom C := by
    have hgen_pi : ∀ n : ℕ, (inferInstance : MeasurableSpace (Fin n → ℝ)) =
        MeasurableSpace.generateFrom (Set.range fun c : Fin n → ℝ ↦
          Set.univ.pi fun j ↦ Set.Ioi (c j)) := fun n ↦ by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · change (⨆ j : Fin n, MeasurableSpace.comap (fun a : Fin n → ℝ ↦ a j) inferInstance) ≤ _
        refine iSup_le fun j ↦ ?_
        rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioi,
          MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        have hEq : (fun a : Fin n → ℝ ↦ a j) ⁻¹' Set.Ioi x =
            ⋃ m : ℕ, Set.univ.pi fun i ↦ Set.Ioi (if i = j then x else -(m : ℝ)) := by
          ext a; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_univ_pi]
          constructor
          · intro hxj
            obtain ⟨m, hm⟩ := (Finset.univ.image (fun i ↦ -a i)).exists_le
            obtain ⟨M, hM⟩ := exists_nat_gt m
            refine ⟨M, fun i ↦ ?_⟩
            split_ifs with hij
            · rwa [hij]
            · have hi := hm (-a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              linarith
          · rintro ⟨m, hm⟩; simpa using hm j
        rw [hEq]
        exact MeasurableSet.iUnion fun m ↦ MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
      · rintro _ ⟨c, rfl⟩; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hspan : ∀ n : ℕ, IsCountablySpanning (Set.range fun c : Fin n → ℝ ↦
        Set.univ.pi fun j ↦ Set.Ioi (c j)) := fun n ↦
      ⟨fun m ↦ Set.univ.pi fun _ ↦ Set.Ioi (-(m : ℝ)), fun m ↦ ⟨fun _ ↦ -(m : ℝ), rfl⟩, by
        ext a; simp only [Set.mem_iUnion, Set.mem_univ_pi, Set.mem_Ioi, Set.mem_univ, iff_true]
        obtain ⟨m, hm⟩ := (Finset.univ.image (fun i ↦ -a i)).exists_le
        obtain ⟨M, hM⟩ := exists_nat_gt m
        exact ⟨M, fun i ↦ by linarith [hm (-a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]⟩⟩
    have hprod := generateFrom_prod_eq (hspan k) (hspan (k - 1))
    rw [← hgen_pi k, ← hgen_pi (k - 1)] at hprod
    rw [hprod]
    refine congrArg MeasurableSpace.generateFrom ?_
    ext S
    simp only [C, Set.mem_range, Set.mem_image2, Prod.exists]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩; exact ⟨c, d, rfl⟩
    · rintro ⟨c, d, rfl⟩; exact ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩
  exact MeasureTheory.ext_of_generate_finite C hC_gen hC_pi
    (by rintro _ ⟨⟨c, d⟩, rfl⟩; exact hall_box c d) hν_univ

end PaperLib.ProbabilityTheory
