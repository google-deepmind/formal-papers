/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.SphericalKhinchin.IsotropicGaussian
public import PaperLib.Probability.Moments.SphericalKhinchin.ShiftedMoment

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# König--Kwapień Sharp Gaussian Comparison for Spherical--Gaussian Sums

This module proves the single-step and multi-term König--Kwapień sharp Gaussian comparison
inequalities for sums of independent random vectors whose summands are each either uniformly
distributed on the Euclidean unit sphere $S(E)$ or isotropic spherical Gaussian $\gamma_{S(E)}$:
* upper comparison for $p \ge 2$ and $d \ge 2$,
* lower comparison for $1 \le q \le 2$ and $d \ge 3$,
* exact $L^2$ norm identity for $d \ge 1$ and $L^q$ integrability for $q \ge 0$,
* pure-spherical corollaries for independent uniform vectors on $S(E)$.

## Main declarations

* `ProbabilityTheory.shiftedSphereMoment_le_integral_isotropicSphereGaussian`: single-step upper
  comparison for $p \ge 2$, $d \ge 2$.
* `ProbabilityTheory.integral_isotropicSphereGaussian_le_shiftedSphereMoment`: single-step lower
  comparison for $1 \le q \le 2$, $d \ge 3$.
* `ProbabilityTheory.integrable_rpow_norm_sum_smul_hybrid`: $L^q$ integrability for weighted
  sums of spherical and isotropic Gaussian vectors ($q \ge 0$).
* `ProbabilityTheory.integral_norm_sq_sum_smul_hybrid`: exact second moment
  $\mathbb{E}\|\sum_i a_i X_i\|^2 = \sum_i a_i^2$ for independent hybrid spherical--Gaussian sums
  ($d \ge 1$).
* `ProbabilityTheory.integral_rpow_norm_sum_smul_le_isotropicSphereGaussian`: König--Kwapień
  sharp Gaussian upper bound for independent hybrid spherical--Gaussian sums ($p \ge 2$, $d \ge 2$).
* `ProbabilityTheory.isotropicSphereGaussian_le_integral_rpow_norm_sum_smul`: König--Kwapień
  sharp Gaussian lower bound for independent hybrid spherical--Gaussian sums
  ($1 \le q \le 2$, $d \ge 3$).
* `ProbabilityTheory.integral_norm_sq_sum_smul_sphere`,
  `ProbabilityTheory.integral_rpow_norm_sum_smul_sphere_le_isotropicSphereGaussian`,
  `ProbabilityTheory.isotropicSphereGaussian_le_integral_rpow_norm_sum_smul_sphere`:
  pure-spherical specializations for independent uniform vectors on $S(E)$.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 5. König--Kwapień Sharp Gaussian Comparison for Hybrid Sums -/

section KonigKwapien

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_rpow_norm_add_smul_uniformSphereMeasure_eq_shiftedSphereMoment
    (v : E) (a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ u : sphere (0 : E) 1, ‖v + a • (u : E)‖ ^ p ∂uniformSphereMeasure E =
      shiftedSphereMoment v p (a ^ 2) := by
  rw [shiftedSphereMoment_def, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 a with ha_pos | ha_neg
  · rw [abs_of_nonneg ha_pos]
  · rw [abs_of_neg ha_neg]
    let negL : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
      Subtype.map negL fun x hx ↦ by simpa using hx
    have hg : Measurable g := negL.continuous.measurable.subtype_map _
    have hf : AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ ‖v + a • (u : E)‖ ^ p)
        (uniformSphereMeasure E) :=
      ((continuous_norm.comp
        (continuous_const.add (continuous_const.smul continuous_subtypeVal))).rpow_const
          fun _ ↦ Or.inr hp).aestronglyMeasurable
    have hmap := negL.map_uniformSphereMeasure
    calc ∫ u : sphere (0 : E) 1, ‖v + a • (u : E)‖ ^ p ∂uniformSphereMeasure E
        = ∫ u : sphere (0 : E) 1, ‖v + a • (u : E)‖ ^ p ∂((uniformSphereMeasure E).map g) := by
            rw [hmap]
      _ = ∫ u : sphere (0 : E) 1, ‖v + a • (g u : E)‖ ^ p ∂uniformSphereMeasure E :=
            integral_map hg.aemeasurable (by rw [hmap]; exact hf)
      _ = ∫ u : sphere (0 : E) 1, ‖v + (-a) • (u : E)‖ ^ p ∂uniformSphereMeasure E := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only [g, negL, Subtype.map]
            simp only [LinearIsometryEquiv.coe_neg, smul_neg, neg_smul]

private lemma integral_rpow_norm_add_smul_uniformSphereAmbientMeasure
    (v : E) (a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ x : E, ‖v + a • x‖ ^ p ∂uniformSphereAmbientMeasure E =
      ∫ u : sphere (0 : E) 1, ‖v + a • (u : E)‖ ^ p ∂uniformSphereMeasure E := by
  have hf : Continuous (fun x : E ↦ ‖v + a • x‖ ^ p) :=
    (continuous_norm.comp
      (continuous_const.add (continuous_const.smul continuous_id))).rpow_const fun _ ↦ Or.inr hp
  rw [uniformSphereAmbientMeasure_def,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]

private lemma integral_rpow_norm_add_smul_isotropicSphereGaussian_eq [Nontrivial E]
    (v : E) (a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun r : ℝ ↦ shiftedSphereMoment v p (a ^ 2 * r ^ 2))
      (chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt) ∧
    ∫ z : E, ‖v + a • z‖ ^ p ∂isotropicSphereGaussian E =
      ∫ r : ℝ, shiftedSphereMoment v p (a ^ 2 * r ^ 2)
        ∂chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt := by
  have hd_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hs_pos : 0 < ((finrank ℝ E : ℝ)⁻¹).sqrt := Real.sqrt_pos.mpr (inv_pos.mpr hd_pos)
  set μχ := chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt
  have : IsProbabilityMeasure μχ := isProbabilityMeasure_chiMeasure hd_pos.le hs_pos
  have hf_cont : Continuous (fun z : E ↦ ‖v + a • z‖ ^ p) :=
    (continuous_norm.comp
      (continuous_const.add (continuous_const.smul continuous_id))).rpow_const fun _ ↦ Or.inr hp
  have hsmul_meas : Measurable (fun q : ℝ × sphere (0 : E) 1 ↦ q.1 • (q.2 : E)) :=
    (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).measurable
  have hpolar : ∫ z : E, ‖v + a • z‖ ^ p ∂isotropicSphereGaussian E =
      ∫ q : ℝ × sphere (0 : E) 1, ‖v + (a * q.1) • (q.2 : E)‖ ^ p
        ∂(μχ.prod (uniformSphereMeasure E)) := by
    rw [← map_smul_prod_chiMeasure_uniformSphereMeasure (E := E),
      integral_map hsmul_meas.aemeasurable hf_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp [mul_smul]
  have hf_int_prod : Integrable (fun q : ℝ × sphere (0 : E) 1 ↦ ‖v + (a * q.1) • (q.2 : E)‖ ^ p)
      (μχ.prod (uniformSphereMeasure E)) := by
    have hbound : ∀ q : ℝ × sphere (0 : E) 1,
        ‖‖v + (a * q.1) • (q.2 : E)‖ ^ p‖ ≤ (2 ^ p) * (‖v‖ ^ p + |a| ^ p * |q.1| ^ p) := by
      intro q
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have htri : ‖v + (a * q.1) • (q.2 : E)‖ ≤ ‖v‖ + |a| * |q.1| := by
        calc ‖v + (a * q.1) • (q.2 : E)‖
            ≤ ‖v‖ + ‖(a * q.1) • (q.2 : E)‖ := norm_add_le _ _
          _ = ‖v‖ + |a| * |q.1| := by
              rw [norm_smul, norm_eq_of_mem_sphere q.2, mul_one, Real.norm_eq_abs, abs_mul]
      have hmax : ‖v‖ + |a| * |q.1| ≤ 2 * max ‖v‖ (|a| * |q.1|) := by
        linarith [le_max_left ‖v‖ (|a| * |q.1|), le_max_right ‖v‖ (|a| * |q.1|)]
      calc ‖v + (a * q.1) • (q.2 : E)‖ ^ p
          ≤ (2 * max ‖v‖ (|a| * |q.1|)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (htri.trans hmax) hp
        _ = 2 ^ p * (max ‖v‖ (|a| * |q.1|)) ^ p :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
        _ ≤ 2 ^ p * (‖v‖ ^ p + (|a| * |q.1|) ^ p) := by
            gcongr
            rcases max_cases ‖v‖ (|a| * |q.1|) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; linarith [Real.rpow_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg q.1)) p]
            · rw [h]; linarith [Real.rpow_nonneg (norm_nonneg v) p]
        _ = 2 ^ p * (‖v‖ ^ p + |a| ^ p * |q.1| ^ p) := by
            rw [Real.mul_rpow (abs_nonneg a) (abs_nonneg q.1)]
    have hchi_rpow : Integrable (fun r : ℝ ↦ |r| ^ p) μχ := by
      have hae := ae_pos_chiMeasure (s := ((finrank ℝ E : ℝ)⁻¹).sqrt) hd_pos
      have hint := (integrable_rpow_chiMeasure_iff hd_pos hs_pos p).mpr (by linarith)
      refine hint.congr (hae.mono fun r hr ↦ ?_)
      simp [abs_of_pos hr]
    have hdom : Integrable (fun q : ℝ × sphere (0 : E) 1 ↦ 2 ^ p * (‖v‖ ^ p + |a| ^ p * |q.1| ^ p))
        (μχ.prod (uniformSphereMeasure E)) :=
      ((integrable_const (‖v‖ ^ p)).add
        ((hchi_rpow.comp_fst (ν := uniformSphereMeasure E)).const_mul (|a| ^ p))).const_mul _
    have hprod_cont : Continuous (fun q : ℝ × sphere (0 : E) 1 ↦ ‖v + (a * q.1) • (q.2 : E)‖ ^ p) :=
      (continuous_norm.comp
        (continuous_const.add
          ((continuous_const.mul continuous_fst).smul
            (continuous_subtypeVal.comp continuous_snd)))).rpow_const fun _ ↦ Or.inr hp
    exact hdom.mono' hprod_cont.aestronglyMeasurable (ae_of_all _ hbound)
  have heq : (fun r : ℝ ↦
        ∫ u : sphere (0 : E) 1, ‖v + (a * r) • (u : E)‖ ^ p ∂uniformSphereMeasure E) =ᵐ[μχ]
      fun r : ℝ ↦ shiftedSphereMoment v p (a ^ 2 * r ^ 2) := by
    refine ae_of_all _ fun r ↦ ?_
    dsimp only
    rw [integral_rpow_norm_add_smul_uniformSphereMeasure_eq_shiftedSphereMoment v (a * r) hp,
      mul_pow]
  refine ⟨hf_int_prod.integral_prod_left.congr heq, ?_⟩
  rw [hpolar, integral_prod _ hf_int_prod]
  exact integral_congr_ae heq

omit [MeasurableSpace E] [BorelSpace E] in
private lemma integral_sq_mul_chiMeasure [Nontrivial E] (a : ℝ) :
    Integrable (fun r : ℝ ↦ a ^ 2 * r ^ 2)
      (chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt) ∧
    ∫ r : ℝ, a ^ 2 * r ^ 2 ∂chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt = a ^ 2 := by
  have hd_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hs_pos : 0 < ((finrank ℝ E : ℝ)⁻¹).sqrt := Real.sqrt_pos.mpr (inv_pos.mpr hd_pos)
  refine ⟨(integrable_pow_chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt 2).const_mul (a ^ 2),
    ?_⟩
  rw [integral_const_mul, integral_sq_chiMeasure hd_pos.le hs_pos,
    Real.sq_sqrt (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne', mul_one]

/-- **Single-step Gaussian comparison ($p \ge 2$, $d \ge 2$).** Replacing a fixed shift $v$ plus
`a • ξ` by $v$ plus `a • Z` (where $\xi \sim \mu_{S(E)}$ and $Z \sim \gamma_{S(E)}$) increases
the $L^p$ norm when $p \ge 2$ and $d \ge 2$. -/
theorem shiftedSphereMoment_le_integral_isotropicSphereGaussian (hd : 2 ≤ finrank ℝ E)
    (v : E) (a : ℝ) {p : ℝ} (hp2 : 2 ≤ p) :
    ∫ u : sphere (0 : E) 1, ‖v + a • (u : E)‖ ^ p ∂uniformSphereMeasure E ≤
      ∫ z : E, ‖v + a • z‖ ^ p ∂isotropicSphereGaussian E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hd_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hs_pos : 0 < ((finrank ℝ E : ℝ)⁻¹).sqrt := Real.sqrt_pos.mpr (inv_pos.mpr hd_pos)
  have : IsProbabilityMeasure (chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt) :=
    isProbabilityMeasure_chiMeasure hd_pos.le hs_pos
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨hint_r, hrhs_eq⟩ := integral_rpow_norm_add_smul_isotropicSphereGaussian_eq v a hp0
  obtain ⟨ht_int, hmean_t⟩ := integral_sq_mul_chiMeasure (E := E) a
  have hjensen := (convexOn_shiftedSphereMoment hd v hp2).map_integral_le
    (continuousOn_shiftedSphereMoment v hp0) isClosed_Ici
    (ae_of_all _ fun r ↦ Set.mem_Ici.mpr (by positivity)) ht_int hint_r
  rw [hmean_t] at hjensen
  rw [integral_rpow_norm_add_smul_uniformSphereMeasure_eq_shiftedSphereMoment v a hp0, hrhs_eq]
  exact hjensen

/-- **Single-step Gaussian comparison ($1 \le q \le 2$, $d \ge 3$).** Replacing `a • Z` by `a • ξ`
(where $\xi \sim \mu_{S(E)}$ and $Z \sim \gamma_{S(E)}$) increases the $L^q$ norm when
$1 \le q \le 2$ and $d \ge 3$. -/
theorem integral_isotropicSphereGaussian_le_shiftedSphereMoment (hd : 3 ≤ finrank ℝ E)
    (v : E) (a : ℝ) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ∫ z : E, ‖v + a • z‖ ^ q ∂isotropicSphereGaussian E ≤
      ∫ u : sphere (0 : E) 1, ‖v + a • (u : E)‖ ^ q ∂uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hd_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hs_pos : 0 < ((finrank ℝ E : ℝ)⁻¹).sqrt := Real.sqrt_pos.mpr (inv_pos.mpr hd_pos)
  have : IsProbabilityMeasure (chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt) :=
    isProbabilityMeasure_chiMeasure hd_pos.le hs_pos
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨hint_r, hrhs_eq⟩ := integral_rpow_norm_add_smul_isotropicSphereGaussian_eq v a hq0
  obtain ⟨ht_int, hmean_t⟩ := integral_sq_mul_chiMeasure (E := E) a
  have hjensen := (concaveOn_shiftedSphereMoment hd v hq1 hq2).le_map_integral
    (continuousOn_shiftedSphereMoment v hq0) isClosed_Ici
    (ae_of_all _ fun r ↦ Set.mem_Ici.mpr (by positivity)) ht_int hint_r
  rw [hmean_t] at hjensen
  rw [integral_rpow_norm_add_smul_uniformSphereMeasure_eq_shiftedSphereMoment v a hq0, hrhs_eq]
  exact hjensen

private lemma integrable_rpow_norm_sum_smul_of_mem {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → E} {p : ℝ}
    (hp : 0 ≤ p) (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY_int : ∀ i, Integrable (fun ω ↦ ‖Y i ω‖ ^ p) P) (a : ι → ℝ) :
    Integrable (fun ω ↦ ‖∑ i, a i • Y i ω‖ ^ p) P := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    exact integrable_const _
  set C : ℝ := (Fintype.card ι : ℝ) ^ p
  have hbound : ∀ ω : Ω, ‖‖∑ i, a i • Y i ω‖ ^ p‖ ≤
      C * ∑ i : ι, |a i| ^ p * ‖Y i ω‖ ^ p := by
    intro ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have htri : ‖∑ i, a i • Y i ω‖ ≤ ∑ i, |a i| * ‖Y i ω‖ := by
      calc ‖∑ i, a i • Y i ω‖
          ≤ ∑ i, ‖a i • Y i ω‖ := norm_sum_le _ _
        _ = ∑ i, |a i| * ‖Y i ω‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
    let g : ι → ℝ := fun i ↦ |a i| * ‖Y i ω‖
    set M : ℝ := Finset.univ.sup' Finset.univ_nonempty g with hM_def
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    have hM_eq : M = g i₀ := by rw [hM_def, hi₀]
    have hM_nn : 0 ≤ M := by
      rw [hM_eq]
      exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have hsum_le : ∑ i : ι, g i ≤ (Fintype.card ι : ℝ) * M := by
      calc ∑ i : ι, g i
          ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ ↦ Finset.le_sup' g (Finset.mem_univ i)
        _ = (Fintype.card ι : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hMp : M ^ p ≤ ∑ i : ι, |a i| ^ p * ‖Y i ω‖ ^ p := by
      rw [hM_eq, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      exact Finset.single_le_sum (f := fun i : ι ↦ |a i| ^ p * ‖Y i ω‖ ^ p)
        (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.mem_univ i₀)
    calc ‖∑ i, a i • Y i ω‖ ^ p
        ≤ ((Fintype.card ι : ℝ) * M) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (htri.trans hsum_le) hp
      _ = C * M ^ p := Real.mul_rpow (Nat.cast_nonneg _) hM_nn
      _ ≤ C * ∑ i : ι, |a i| ^ p * ‖Y i ω‖ ^ p := by gcongr
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖∑ i, a i • Y i ω‖ ^ p) P := by
    have hsum_meas : AEMeasurable (fun ω ↦ ∑ i, a i • Y i ω) P :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY_meas i).const_smul (a i)
    exact ((continuous_norm.rpow_const fun _ ↦ Or.inr hp).measurable.comp_aemeasurable
      hsum_meas).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ C * ∑ i : ι, |a i| ^ p * ‖Y i ω‖ ^ p) P :=
    (integrable_finsetSum _ fun i _ ↦ (hY_int i).const_mul (|a i| ^ p)).const_mul C
  exact hdom.mono' hmeas (ae_of_all _ hbound)

private lemma isProbabilityMeasure_of_hybrid_law [Nontrivial E] {μ : Measure E}
    (hμ : μ = uniformSphereAmbientMeasure E ∨ μ = isotropicSphereGaussian E) :
    IsProbabilityMeasure μ := by
  rcases hμ with rfl | rfl <;> infer_instance

private lemma integrable_rpow_norm_of_hybrid_law [Nontrivial E] {μ : Measure E}
    (hμ : μ = uniformSphereAmbientMeasure E ∨ μ = isotropicSphereGaussian E)
    {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : E ↦ ‖x‖ ^ q) μ := by
  rcases hμ with rfl | rfl
  · refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [ae_norm_eq_one_uniformSphereAmbientMeasure (E := E)] with x hx
    rw [hx, Real.one_rpow]
  · have hd_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
    exact (integrable_rpow_norm_isotropicSphereGaussian_iff q).mpr (by linarith)

private lemma integral_rpow_norm_sum_smul_pi_le_of_eq_ne {ι : Type*} [Fintype ι]
    {μ ν : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℝ} (hp : 0 ≤ p)
    (hμ_int : ∀ i, Integrable (fun x : E ↦ ‖x‖ ^ p) (μ i))
    (hν_int : ∀ i, Integrable (fun x : E ↦ ‖x‖ ^ p) (ν i))
    (a : ι → ℝ) (i₀ : ι) (heq : ∀ i ≠ i₀, μ i = ν i)
    (hstep : ∀ v : E,
      ∫ x : E, ‖v + a i₀ • x‖ ^ p ∂μ i₀ ≤ ∫ x : E, ‖v + a i₀ • x‖ ^ p ∂ν i₀) :
    ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi μ ≤
      ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi ν := by
  classical
  let pred : ι → Prop := fun i ↦ i = i₀
  let _ : Unique {i : ι // pred i} := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨_, hi⟩ ↦ Subtype.ext hi⟩
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) pred
  let e₂ := MeasurableEquiv.piUnique (fun _ : {i : ι // pred i} ↦ E)
  let Φ : (ι → E) → E × ({i : ι // ¬ pred i} → E) := Prod.map e₂ id ∘ e₁
  have hΦ_eval : ∀ x : ι → E,
      (∑ i : ι, a i • x i) =
        (∑ j : {i : ι // ¬ pred i}, a j.val • (Φ x).2 j) + a i₀ • (Φ x).1 := by
    intro x
    rw [← Fintype.sum_subtype_add_sum_subtype pred (fun i ↦ a i • x i), add_comm]
    congr 1
    rw [Finset.sum_eq_single ⟨i₀, rfl⟩]
    · rfl
    · rintro ⟨i, hi⟩ _ hne; exact absurd (Subtype.ext hi) hne
    · intro h; exact absurd (@Finset.mem_univ _ (Subtype.fintype pred) _) h
  let F : E × ({i : ι // ¬ pred i} → E) → ℝ :=
    fun q ↦ ‖(∑ j : {i : ι // ¬ pred i}, a j.val • q.2 j) + a i₀ • q.1‖ ^ p
  have hF_cont : Continuous F :=
    (continuous_norm.comp
      ((continuous_finsetSum _ fun j _ ↦
        continuous_const.smul ((continuous_apply j).comp continuous_snd)).add
        (continuous_const.smul continuous_fst))).rpow_const fun _ ↦ Or.inr hp
  set π_rest : Measure ({i : ι // ¬ pred i} → E) :=
    Measure.pi fun i : {i : ι // ¬ pred i} ↦ μ i.val
  have hπ_eq : (Measure.pi fun i : {i : ι // ¬ pred i} ↦ ν i.val) = π_rest := by
    congr 1; funext i; exact (heq i.val i.property).symm
  have hΦ_μ : MeasurePreserving Φ (Measure.pi μ) ((μ i₀).prod π_rest) := by
    have h1 : MeasurePreserving e₂
        (@Measure.pi {i : ι // pred i} (fun _ ↦ E) (Subtype.fintype pred) _ fun i ↦ μ i.val)
        (μ i₀) := by
      convert measurePreserving_piUnique (fun i : {i : ι // pred i} ↦ μ i.val)
    exact (h1.prod (MeasurePreserving.id _)).comp
      (measurePreserving_piEquivPiSubtypeProd μ pred)
  have hΦ_ν : MeasurePreserving Φ (Measure.pi ν) ((ν i₀).prod π_rest) := by
    rw [← hπ_eq]
    have h1 : MeasurePreserving e₂
        (@Measure.pi {i : ι // pred i} (fun _ ↦ E) (Subtype.fintype pred) _ fun i ↦ ν i.val)
        (ν i₀) := by
      convert measurePreserving_piUnique (fun i : {i : ι // pred i} ↦ ν i.val)
    exact (h1.prod (MeasurePreserving.id _)).comp
      (measurePreserving_piEquivPiSubtypeProd ν pred)
  have hcomp_eq : (fun x : ι → E ↦ ‖∑ i, a i • x i‖ ^ p) = F ∘ Φ := by
    funext x; simp only [Function.comp_apply, F, hΦ_eval]
  have hint_pi_μ : Integrable (fun x : ι → E ↦ ‖∑ i, a i • x i‖ ^ p) (Measure.pi μ) :=
    integrable_rpow_norm_sum_smul_of_mem hp
      (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (fun i ↦ (measurePreserving_eval μ i).integrable_comp_of_integrable (hμ_int i)) a
  have hint_pi_ν : Integrable (fun x : ι → E ↦ ‖∑ i, a i • x i‖ ^ p) (Measure.pi ν) :=
    integrable_rpow_norm_sum_smul_of_mem hp
      (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (fun i ↦ (measurePreserving_eval ν i).integrable_comp_of_integrable (hν_int i)) a
  have hF_int_μ : Integrable F ((μ i₀).prod π_rest) := by
    rw [← hΦ_μ.map_eq,
      integrable_map_measure hF_cont.aestronglyMeasurable hΦ_μ.measurable.aemeasurable, ← hcomp_eq]
    exact hint_pi_μ
  have hF_int_ν : Integrable F ((ν i₀).prod π_rest) := by
    rw [← hΦ_ν.map_eq,
      integrable_map_measure hF_cont.aestronglyMeasurable hΦ_ν.measurable.aemeasurable, ← hcomp_eq]
    exact hint_pi_ν
  have hLHS : ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi μ =
      ∫ y : {i : ι // ¬ pred i} → E, ∫ z : E, F (z, y) ∂μ i₀ ∂π_rest := by
    rw [← integral_prod_symm F hF_int_μ, ← hΦ_μ.map_eq,
      integral_map hΦ_μ.measurable.aemeasurable hF_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [F, hΦ_eval])
  have hRHS : ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi ν =
      ∫ y : {i : ι // ¬ pred i} → E, ∫ z : E, F (z, y) ∂ν i₀ ∂π_rest := by
    rw [← integral_prod_symm F hF_int_ν, ← hΦ_ν.map_eq,
      integral_map hΦ_ν.measurable.aemeasurable hF_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [F, hΦ_eval])
  rw [hLHS, hRHS]
  refine integral_mono hF_int_μ.integral_prod_right hF_int_ν.integral_prod_right fun y ↦ ?_
  dsimp only [F]
  exact hstep _

private lemma integral_rpow_norm_sum_smul_pi_le {ι : Type*} [Fintype ι]
    {μ ν : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℝ} (hp : 0 ≤ p)
    (hμ_int : ∀ i, Integrable (fun x : E ↦ ‖x‖ ^ p) (μ i))
    (hν_int : ∀ i, Integrable (fun x : E ↦ ‖x‖ ^ p) (ν i))
    (a : ι → ℝ)
    (hstep : ∀ i (v : E),
      ∫ x : E, ‖v + a i • x‖ ^ p ∂μ i ≤ ∫ x : E, ‖v + a i • x‖ ^ p ∂ν i) :
    ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi μ ≤
      ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi ν := by
  classical
  let e := Fintype.equivFin ι
  set n := Fintype.card ι
  let ρ : ℕ → ι → Measure E := fun k i ↦ if (e i : ℕ) < k then ν i else μ i
  have hρ_prob : ∀ k i, IsProbabilityMeasure (ρ k i) := fun k i ↦ by
    dsimp only [ρ]; split_ifs <;> infer_instance
  have hρ_int : ∀ k i, Integrable (fun x : E ↦ ‖x‖ ^ p) (ρ k i) := fun k i ↦ by
    dsimp only [ρ]; split_ifs
    · exact hν_int i
    · exact hμ_int i
  have hchain : ∀ k ≤ n,
      ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi (ρ 0) ≤
        ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi (ρ k) := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        have hk_lt : k < n := Nat.lt_of_succ_le hk
        refine (ih hk_lt.le).trans ?_
        let i₀ : ι := e.symm ⟨k, hk_lt⟩
        have hi₀ : (e i₀ : ℕ) = k := by simp [i₀]
        refine integral_rpow_norm_sum_smul_pi_le_of_eq_ne hp (hρ_int k) (hρ_int (k + 1)) a i₀
          (fun i hi ↦ ?_) (fun v ↦ ?_)
        · have he_ne : (e i : ℕ) ≠ k := fun hek ↦
            hi (e.injective (Fin.ext (by simpa [hi₀] using hek)))
          dsimp only [ρ]
          split_ifs with h1 h2 <;> first | rfl | omega
        · simp only [ρ, hi₀, lt_self_iff_false, ↓reduceIte, Nat.lt_add_one]
          exact hstep i₀ v
  have hρ0 : ρ 0 = μ := by funext i; simp [ρ]
  have hρn : ρ n = ν := by funext i; simp [ρ, (e i).isLt]
  simpa only [hρ0, hρn] using hchain n le_rfl

private lemma integral_rpow_norm_sum_smul_pi_isotropicSphereGaussian {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (p : ℝ) :
    ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi (fun _ : ι ↦ isotropicSphereGaussian E) =
      (∑ i, a i ^ 2) ^ (p / 2) * ∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E := by
  have hind : iIndepFun (fun i (x : ι → E) ↦ x i)
      (Measure.pi fun _ : ι ↦ isotropicSphereGaussian E) :=
    iIndepFun_pi (μ := fun _ : ι ↦ isotropicSphereGaussian E) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)
  have hZ : ∀ i, HasLaw (fun x : ι → E ↦ x i) (isotropicSphereGaussian E)
      (Measure.pi fun _ : ι ↦ isotropicSphereGaussian E) := fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ isotropicSphereGaussian E) i).hasLaw
  exact integral_rpow_norm_sum_smul_isotropicSphereGaussian hind hZ a p

private lemma integral_rpow_norm_sum_smul_eq_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → E} (hind : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (a : ι → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ ω, ‖∑ i, a i • X i ω‖ ^ p ∂P =
      ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi (fun i ↦ P.map (X i)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i)) P :=
    hind.hasLaw_pi fun i ↦ hasLaw_map (hX_meas i)
  have hf : Continuous (fun x : ι → E ↦ ‖∑ i, a i • x i‖ ^ p) :=
    (continuous_norm.comp
      (continuous_finsetSum _ fun i _ ↦ continuous_const.smul (continuous_apply i))).rpow_const
      fun _ ↦ Or.inr hp
  exact hpi.integral_comp hf.aestronglyMeasurable

private lemma integral_rpow_norm_sum_smul_hybrid_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [Nontrivial E] {X : ι → Ω → E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : ι → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hstep : ∀ i (v : E),
      ∫ u : sphere (0 : E) 1, ‖v + a i • (u : E)‖ ^ p ∂uniformSphereMeasure E ≤
        ∫ z : E, ‖v + a i • z‖ ^ p ∂isotropicSphereGaussian E) :
    ∫ ω, ‖∑ i, a i • X i ω‖ ^ p ∂P ≤
      (∑ i, a i ^ 2) ^ (p / 2) * ∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E := by
  have hμ_mem : ∀ i, P.map (X i) = uniformSphereAmbientMeasure E ∨
      P.map (X i) = isotropicSphereGaussian E := fun i ↦ (hX i).imp HasLaw.map_eq HasLaw.map_eq
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) :=
    fun i ↦ isProbabilityMeasure_of_hybrid_law (hμ_mem i)
  calc ∫ ω, ‖∑ i, a i • X i ω‖ ^ p ∂P
      = ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p ∂Measure.pi (fun i ↦ P.map (X i)) :=
        integral_rpow_norm_sum_smul_eq_pi hind
          (fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable) a hp
    _ ≤ ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ p
          ∂Measure.pi (fun _ : ι ↦ isotropicSphereGaussian E) := by
        refine integral_rpow_norm_sum_smul_pi_le hp
          (fun i ↦ integrable_rpow_norm_of_hybrid_law (hμ_mem i) hp)
          (fun _ ↦ integrable_rpow_norm_of_hybrid_law (Or.inr rfl) hp) a fun i v ↦ ?_
        rcases hμ_mem i with hS | hG
        · rw [hS, integral_rpow_norm_add_smul_uniformSphereAmbientMeasure v (a i) hp]
          exact hstep i v
        · rw [hG]
    _ = (∑ i, a i ^ 2) ^ (p / 2) * ∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E :=
        integral_rpow_norm_sum_smul_pi_isotropicSphereGaussian a p

private lemma isotropicSphereGaussian_le_integral_rpow_norm_sum_smul_hybrid {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [Nontrivial E] {X : ι → Ω → E}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : ι → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ i (v : E),
      ∫ z : E, ‖v + a i • z‖ ^ q ∂isotropicSphereGaussian E ≤
        ∫ u : sphere (0 : E) 1, ‖v + a i • (u : E)‖ ^ q ∂uniformSphereMeasure E) :
    (∑ i, a i ^ 2) ^ (q / 2) * ∫ z : E, ‖z‖ ^ q ∂isotropicSphereGaussian E ≤
      ∫ ω, ‖∑ i, a i • X i ω‖ ^ q ∂P := by
  have hμ_mem : ∀ i, P.map (X i) = uniformSphereAmbientMeasure E ∨
      P.map (X i) = isotropicSphereGaussian E := fun i ↦ (hX i).imp HasLaw.map_eq HasLaw.map_eq
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) :=
    fun i ↦ isProbabilityMeasure_of_hybrid_law (hμ_mem i)
  calc (∑ i, a i ^ 2) ^ (q / 2) * ∫ z : E, ‖z‖ ^ q ∂isotropicSphereGaussian E
      = ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ q
          ∂Measure.pi (fun _ : ι ↦ isotropicSphereGaussian E) :=
        (integral_rpow_norm_sum_smul_pi_isotropicSphereGaussian a q).symm
    _ ≤ ∫ x : ι → E, ‖∑ i, a i • x i‖ ^ q ∂Measure.pi (fun i ↦ P.map (X i)) := by
        refine integral_rpow_norm_sum_smul_pi_le hq
          (fun _ ↦ integrable_rpow_norm_of_hybrid_law (Or.inr rfl) hq)
          (fun i ↦ integrable_rpow_norm_of_hybrid_law (hμ_mem i) hq) a fun i v ↦ ?_
        rcases hμ_mem i with hS | hG
        · rw [hS, integral_rpow_norm_add_smul_uniformSphereAmbientMeasure v (a i) hq]
          exact hstep i v
        · rw [hG]
    _ = ∫ ω, ‖∑ i, a i • X i ω‖ ^ q ∂P :=
        (integral_rpow_norm_sum_smul_eq_pi hind
          (fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable) a hq).symm

private lemma integral_sq_norm_add_smul_eq_of_hybrid_law [Nontrivial E] {μ : Measure E}
    (hμ : μ = uniformSphereAmbientMeasure E ∨ μ = isotropicSphereGaussian E) (v : E) (a : ℝ) :
    ∫ x : E, ‖v + a • x‖ ^ 2 ∂μ = ‖v‖ ^ 2 + a ^ 2 := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_hybrid_law hμ
  have hsq_int : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa only [Real.rpow_two] using integrable_rpow_norm_of_hybrid_law hμ (q := 2) zero_le_two
  have hid_int : Integrable (id : E → E) μ :=
    ((integrable_const (1 : ℝ)).add hsq_int).mono' aestronglyMeasurable_id
      (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply, id_eq]
        nlinarith [sq_nonneg (‖x‖ - 1)])
  have hmean : ∫ x : E, x ∂μ = 0 := by
    rcases hμ with rfl | rfl
    · exact integral_id_uniformSphereAmbientMeasure
    · exact integral_id_isotropicSphereGaussian
  have hsq : ∫ x : E, ‖x‖ ^ 2 ∂μ = 1 := by
    rcases hμ with rfl | rfl
    · have hae : (fun x : E ↦ ‖x‖ ^ 2) =ᵐ[uniformSphereAmbientMeasure E] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_norm_eq_one_uniformSphereAmbientMeasure (E := E)] with x hx
        rw [hx, one_pow]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    · exact integral_norm_sq_isotropicSphereGaussian
  have hexpand : (fun x : E ↦ ‖v + a • x‖ ^ 2) =
      fun x ↦ (‖v‖ ^ 2 + (2 * a) * ⟪v, x⟫) + a ^ 2 * ‖x‖ ^ 2 := by
    funext x
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hinner_int : Integrable (fun x : E ↦ ⟪v, x⟫) μ := (innerSL ℝ v).integrable_comp hid_int
  have hinner_zero : ∫ x : E, ⟪v, x⟫ ∂μ = 0 := by
    have hcomm := (innerSL ℝ v).integral_comp_comm hid_int
    simpa only [innerSL_apply_apply, id_eq, hmean, inner_zero_right] using hcomm
  rw [hexpand,
    integral_add (f := fun x ↦ ‖v‖ ^ 2 + (2 * a) * ⟪v, x⟫) (g := fun x ↦ a ^ 2 * ‖x‖ ^ 2)
      ((integrable_const (‖v‖ ^ 2)).add (hinner_int.const_mul (2 * a)))
      (hsq_int.const_mul (a ^ 2)),
    integral_add (f := fun _ ↦ ‖v‖ ^ 2) (g := fun x ↦ (2 * a) * ⟪v, x⟫)
      (integrable_const (‖v‖ ^ 2)) (hinner_int.const_mul (2 * a)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, hinner_zero, hsq]
  ring

/-- **Integrability of weighted hybrid spherical--Gaussian sums ($q \ge 0$).** If each $X_i$ has
either the ambient uniform spherical law `uniformSphereAmbientMeasure E` or the isotropic
spherical Gaussian law `isotropicSphereGaussian E` on a finite measure space, then
$\|\sum_i a_i X_i\|^q$ is integrable for every $q \ge 0$. -/
theorem integrable_rpow_norm_sum_smul_hybrid {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → E}
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : ι → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω ↦ ‖∑ i, a i • X i ω‖ ^ q) P := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : (fun ω ↦ ‖∑ i, a i • X i ω‖ ^ q) = fun _ ↦ (0 : ℝ) ^ q := by
      funext ω; rw [Subsingleton.elim (∑ i, a i • X i ω) 0, norm_zero]
    rw [hzero]
    exact integrable_const _
  refine integrable_rpow_norm_sum_smul_of_mem hq
    (fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable) (fun i ↦ ?_) a
  rcases hX i with hS | hG
  · exact hS.integrable_fun_comp (integrable_rpow_norm_of_hybrid_law (Or.inl rfl) hq)
  · exact hG.integrable_fun_comp (integrable_rpow_norm_of_hybrid_law (Or.inr rfl) hq)

/-- **Exact second moment for independent hybrid spherical--Gaussian sums ($d \ge 1$).**
If $d = \mathrm{finrank}_{\mathbb{R}} E \ge 1$ and $(X_i)_{i \in \iota}$ are independent random
vectors each having law `uniformSphereAmbientMeasure E` or `isotropicSphereGaussian E`, then
$\mathbb{E}\|\sum_i a_i X_i\|^2 = \sum_i a_i^2$. -/
theorem integral_norm_sq_sum_smul_hybrid {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 1 ≤ finrank ℝ E) {X : ι → Ω → E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : ι → ℝ) :
    ∫ ω, ‖∑ i, a i • X i ω‖ ^ 2 ∂P = ∑ i, a i ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hstep_eq : ∀ i (v : E),
      ∫ u : sphere (0 : E) 1, ‖v + a i • (u : E)‖ ^ (2 : ℝ) ∂uniformSphereMeasure E =
        ∫ z : E, ‖v + a i • z‖ ^ (2 : ℝ) ∂isotropicSphereGaussian E := fun i v ↦ by
    rw [← integral_rpow_norm_add_smul_uniformSphereAmbientMeasure v (a i) zero_le_two]
    simp only [Real.rpow_two]
    rw [integral_sq_norm_add_smul_eq_of_hybrid_law (Or.inl rfl),
      integral_sq_norm_add_smul_eq_of_hybrid_law (Or.inr rfl)]
  have h_eq : ∫ ω, ‖∑ i, a i • X i ω‖ ^ (2 : ℝ) ∂P =
      (∑ i, a i ^ 2) ^ ((2 : ℝ) / 2) * ∫ z : E, ‖z‖ ^ (2 : ℝ) ∂isotropicSphereGaussian E :=
    le_antisymm
      (integral_rpow_norm_sum_smul_hybrid_le hind hX a zero_le_two fun i v ↦ (hstep_eq i v).le)
      (isotropicSphereGaussian_le_integral_rpow_norm_sum_smul_hybrid hind hX a zero_le_two
        fun i v ↦ (hstep_eq i v).ge)
  rw [div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one] at h_eq
  simpa only [Real.rpow_two, integral_norm_sq_isotropicSphereGaussian, mul_one] using h_eq

/-- **König--Kwapień sharp Gaussian upper bound ($p \ge 2$, $d \ge 2$).**
Let $d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, and let $(X_i)_{i \in \iota}$ be independent
random vectors in $E$ such that each $X_i$ has either the ambient uniform spherical law
`uniformSphereAmbientMeasure E` or the isotropic spherical Gaussian law
`isotropicSphereGaussian E`. Then for every $p \ge 2$ and every scalar family
$a : \iota \to \mathbb{R}$,
$\mathbb{E}\big\|\sum_i a_i X_i\big\|^p \le
(\sum_i a_i^2)^{p/2} \int_E \|z\|^p\,\mathrm{d}\gamma_{S(E)}(z)$. -/
theorem integral_rpow_norm_sum_smul_le_isotropicSphereGaussian {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} (hd : 2 ≤ finrank ℝ E) {X : ι → Ω → E}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : ι → ℝ) {p : ℝ} (hp2 : 2 ≤ p) :
    ∫ ω, ‖∑ i, a i • X i ω‖ ^ p ∂P ≤
      (∑ i, a i ^ 2) ^ (p / 2) * ∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact integral_rpow_norm_sum_smul_hybrid_le hind hX a (by linarith) fun i v ↦
    shiftedSphereMoment_le_integral_isotropicSphereGaussian hd v (a i) hp2

/-- **König--Kwapień sharp Gaussian lower bound ($1 \le q \le 2$, $d \ge 3$).**
Let $d = \mathrm{finrank}_{\mathbb{R}} E \ge 3$, and let $(X_i)_{i \in \iota}$ be independent
random vectors in $E$ such that each $X_i$ has either the ambient uniform spherical law
`uniformSphereAmbientMeasure E` or the isotropic spherical Gaussian law
`isotropicSphereGaussian E`. Then for every $1 \le q \le 2$ and every scalar family
$a : \iota \to \mathbb{R}$,
$(\sum_i a_i^2)^{q/2} \int_E \|z\|^q\,\mathrm{d}\gamma_{S(E)}(z) \le
\mathbb{E}\big\|\sum_i a_i X_i\big\|^q$. -/
theorem isotropicSphereGaussian_le_integral_rpow_norm_sum_smul {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} (hd : 3 ≤ finrank ℝ E) {X : ι → Ω → E}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : ι → ℝ) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∑ i, a i ^ 2) ^ (q / 2) * ∫ z : E, ‖z‖ ^ q ∂isotropicSphereGaussian E ≤
      ∫ ω, ‖∑ i, a i • X i ω‖ ^ q ∂P := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact isotropicSphereGaussian_le_integral_rpow_norm_sum_smul_hybrid hind hX a (by linarith)
    fun i v ↦ integral_isotropicSphereGaussian_le_shiftedSphereMoment hd v (a i) hq1 hq2

/-- **Exact second moment for independent uniform spherical sums ($d \ge 1$).**
If $d = \mathrm{finrank}_{\mathbb{R}} E \ge 1$ and $(\xi_i)_{i \in \iota}$ are independent uniform
random vectors on $S(E)$, then $\mathbb{E}\|\sum_i a_i \xi_i\|^2 = \sum_i a_i^2$. -/
theorem integral_norm_sq_sum_smul_sphere {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 1 ≤ finrank ℝ E) {ξ : ι → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) (a : ι → ℝ) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ 2 ∂P = ∑ i, a i ^ 2 :=
  integral_norm_sq_sum_smul_hybrid hd
    (hind.comp (fun _ ↦ Subtype.val) (fun _ ↦ measurable_subtypeVal))
    (fun i ↦ Or.inl
      ((HasLaw.mk measurable_subtypeVal.aemeasurable
        (uniformSphereAmbientMeasure_def E).symm).fun_comp (hξ i))) a

/-- **König--Kwapień sharp Gaussian upper bound for spherical sums ($p \ge 2$, $d \ge 2$).**
Let $d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, and let $(\xi_i)_{i \in \iota}$ be independent
uniform random vectors on $S(E)$. Then for every $p \ge 2$ and every scalar family
$a : \iota \to \mathbb{R}$,
$\mathbb{E}\big\|\sum_i a_i \xi_i\big\|^p \le
(\sum_i a_i^2)^{p/2} \int_E \|z\|^p\,\mathrm{d}\gamma_{S(E)}(z)$. -/
theorem integral_rpow_norm_sum_smul_sphere_le_isotropicSphereGaussian {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} (hd : 2 ≤ finrank ℝ E)
    {ξ : ι → Ω → sphere (0 : E) 1} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    (a : ι → ℝ) {p : ℝ} (hp2 : 2 ≤ p) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P ≤
      (∑ i, a i ^ 2) ^ (p / 2) * ∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E :=
  integral_rpow_norm_sum_smul_le_isotropicSphereGaussian hd
    (hind.comp (fun _ ↦ Subtype.val) (fun _ ↦ measurable_subtypeVal))
    (fun i ↦ Or.inl
      ((HasLaw.mk measurable_subtypeVal.aemeasurable
        (uniformSphereAmbientMeasure_def E).symm).fun_comp (hξ i))) a hp2

/-- **König--Kwapień sharp Gaussian lower bound for spherical sums ($1 \le q \le 2$, $d \ge 3$).**
Let $d = \mathrm{finrank}_{\mathbb{R}} E \ge 3$, and let $(\xi_i)_{i \in \iota}$ be independent
uniform random vectors on $S(E)$. Then for every $1 \le q \le 2$ and every scalar family
$a : \iota \to \mathbb{R}$,
$(\sum_i a_i^2)^{q/2} \int_E \|z\|^q\,\mathrm{d}\gamma_{S(E)}(z) \le
\mathbb{E}\big\|\sum_i a_i \xi_i\big\|^q$. -/
theorem isotropicSphereGaussian_le_integral_rpow_norm_sum_smul_sphere {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} (hd : 3 ≤ finrank ℝ E)
    {ξ : ι → Ω → sphere (0 : E) 1} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    (a : ι → ℝ) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∑ i, a i ^ 2) ^ (q / 2) * ∫ z : E, ‖z‖ ^ q ∂isotropicSphereGaussian E ≤
      ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ q ∂P :=
  isotropicSphereGaussian_le_integral_rpow_norm_sum_smul hd
    (hind.comp (fun _ ↦ Subtype.val) (fun _ ↦ measurable_subtypeVal))
    (fun i ↦ Or.inl
      ((HasLaw.mk measurable_subtypeVal.aemeasurable
        (uniformSphereAmbientMeasure_def E).symm).fun_comp (hξ i))) a hq1 hq2

end KonigKwapien

end ProbabilityTheory
