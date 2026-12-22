module

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import PaperLib.Analysis.PDE.FractionalHeatRegularity
public import PaperLib.Analysis.PDE.MarchaudAbelIdentity
public import PaperLib.Analysis.PDE.MasterHeatSemigroup
public import PaperLib.Analysis.PDE.ParabolicHolder
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Global Temporal Regularity and Joint Uniform Continuity for the Fractional Heat Operator

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
fractional order `s ∈ (0, 1)`, this module establishes a uniform temporal Hölder modulus of
continuity, joint space-time uniform continuity, and uniform equicontinuity of space-time translates
for globally bounded functions `u: E × ℝ → ℝ` belonging to
`ParabolicHolder.IsLocalParabolicHolder α Set.univ` (`s < α`) whose fractional heat master
operator `FractionalHeat.masterOperator s u` is globally bounded on `E × ℝ`, proved under
standard Lean axioms:

1. **Closed-form temporal modulus and joint uniform continuity**: combining
   `MarchaudAbelIdentity.marchaud_abel_representation` at horizon `R = √h` (`0 < h < 1`) with the
   backward heat-semigroup commutation, $L^1$ heat-kernel difference bounds, and space-time
   mollification from `MasterHeatSemigroup` yields
   `|u (x, t₂) - u (x, t₁)| ≤ L * |t₂ - t₁| ^ min (s / 2) ((1 - s) / 2)` with `L ≥ 0` depending
   only on `E`, `s`, `Mu`, `MF`, hence joint `UniformContinuous u` and `UniformEquicontinuous`
   space-time translates.
2. **Base-case witnesses and hypothesis sharpness**: smooth compactly supported cutoffs realize all
   hypotheses and `UniformContinuous`, while `u (x, t) = sin (t ^ 2)` on `ℝ × ℝ` shows that
   global boundedness of `masterOperator s u` cannot be omitted.

## Main declarations

* `FractionalHeat.exists_uniform_temporal_modulus_of_bdd_masterOperator`,
  `FractionalHeat.uniformContinuous_time_of_bdd_masterOperator`.
* `FractionalHeat.uniformContinuous_of_bdd_masterOperator`,
  `FractionalHeat.uniformEquicontinuous_translates_of_bdd_masterOperator`.
* `FractionalHeat.uniformContinuous_of_contDiff_hasCompactSupport`,
  `FractionalHeat.exists_nonconst_bdd_masterOperator_uniformContinuous`.
* `FractionalHeat.isLocalParabolicHolder_sin_time_sq`,
  `FractionalHeat.not_uniformContinuous_sin_time_sq`,
  `FractionalHeat.not_bdd_masterOperator_sin_time_sq`.

## Source correspondence

* Literature references: M. Riesz, *Acta Math.* 81 (1949), 1--223 (announcing 1938);
  P. R. Stinga & J. L. Torrea, *SIAM J. Math. Anal.* 49 (2017), 3893--3924;
  L. Caffarelli & L. Silvestre, in *Advances in Analysis: The Legacy of Elias M. Stein*,
  Princeton Mathematical Series, vol. 50, Princeton University Press, Princeton, NJ, 2014, 63--83.
*
  `FractionalHeat.exists_uniform_temporal_modulus_of_bdd_masterOperator`,
  `FractionalHeat.uniformContinuous_time_of_bdd_masterOperator`.
*
  `FractionalHeat.uniformContinuous_of_bdd_masterOperator`,
  `FractionalHeat.uniformEquicontinuous_translates_of_bdd_masterOperator`.
*
  `FractionalHeat.uniformContinuous_of_contDiff_hasCompactSupport`,
  `FractionalHeat.exists_nonconst_bdd_masterOperator_uniformContinuous`.
*
  `FractionalHeat.isLocalParabolicHolder_sin_time_sq`,
  `FractionalHeat.not_uniformContinuous_sin_time_sq`,
  `FractionalHeat.not_bdd_masterOperator_sin_time_sq`.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FractionalHeat

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

private lemma abs_sub_le_two_mul {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a - b| ≤ 2 * M :=
  abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).2],
    by linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]⟩

/-! ### Uniform Temporal Hölder Modulus, Joint Uniform Continuity, and Translates -/

section TemporalModulus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrableOn_abelWeight_mul {s R M : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioi R)) (hφ_bdd : ∀ σ ∈ Set.Ioi R, |φ σ| ≤ M) :
    IntegrableOn (fun σ : ℝ ↦ abelWeight s R σ * φ σ) (Set.Ioi R) volume := by
  have hw := integrableOn_abelWeight hs₀ hs₁ hR
  refine (hw.const_mul M).mono' (hw.aestronglyMeasurable.mul
    (hφ_cont.aestronglyMeasurable measurableSet_Ioi)) ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun σ hσ ↦ ?_))
  have hw_nn := abelWeight_nonneg hs₀ hs₁ hR.le hσ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ_bdd σ hσ) hw_nn

private theorem heatBackward_marchaud_abel_sub_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : E × ℝ → ℝ} (hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v)
    {Mu MF Mt Mxx : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF) (hMt : 0 ≤ Mt) (hMxx : 0 ≤ Mxx)
    (hv_bdd : ∀ q, |v q| ≤ Mu) (hFv_bdd : ∀ q, |masterOperator s v q| ≤ MF)
    (hv_t : ∀ x : E, ∀ t₁ t₂ : ℝ, |v (x, t₁) - v (x, t₂)| ≤ Mt * |t₁ - t₂|)
    (hv_xx : ∀ y : E, ∀ t : ℝ, ‖iteratedFDeriv ℝ 2 (fun y' : E ↦ v (y', t)) y‖ ≤ Mxx)
    (x : E) {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hh_lt : t₂ - t₁ < 1) :
    |v (x, t₂) - v (x, t₁)| ≤
      (2 * Mu * ((Real.Gamma s * Real.Gamma (1 - s)) * (1 - s))⁻¹ +
        Mu * heatSubL1Const E + 2 * MF / (s * Real.Gamma s)) *
        (t₂ - t₁) ^ min (s / 2) ((1 - s) / 2) := by
  have hv_cont := hv_smooth.continuous
  have hv_xsmooth : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ v (y, t)) := fun t ↦
    hv_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hF_cont := continuous_masterOperator_of_smooth_bounds hs₀ hs₁ hv_smooth hMt hMxx hv_bdd
    hv_t hv_xx
  set h : ℝ := t₂ - t₁; have hh₀ : 0 < h := sub_pos.mpr ht₁₂
  set R : ℝ := √h; have hR₀ : 0 < R := Real.sqrt_pos.mpr hh₀
  have hdiv : h / R = h ^ (1 / 2 : ℝ) := by
    dsimp [R]; nth_rw 1 [← Real.rpow_one h]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hh₀]; norm_num
  set c_w : ℝ := ((Real.Gamma s * Real.Gamma (1 - s)) * (1 - s))⁻¹
  have hgam_pos := Real.Gamma_pos_of_pos hs₀; have := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  set γ : ℝ := min (s / 2) ((1 - s) / 2)
  have hp_1ms := Real.rpow_le_rpow_of_exponent_ge hh₀ hh_lt.le (min_le_right (s / 2) ((1 - s) / 2))
  have hp_half := Real.rpow_le_rpow_of_exponent_ge hh₀ hh_lt.le
    ((min_le_left (s / 2) ((1 - s) / 2)).trans (by linarith : s / 2 ≤ 1 / 2))
  have hp_s := Real.rpow_le_rpow_of_exponent_ge hh₀ hh_lt.le (min_le_left (s / 2) ((1 - s) / 2))
  let g₁ : ℝ → ℝ := fun δ ↦ heatBackward v δ (x, t₁)
  let g₂ : ℝ → ℝ := fun δ ↦ heatBackward v δ (x, t₂)
  have hg_rep : ∀ τ, heatBackward v 0 (x, τ) =
      (∫ σ in Set.Ioi R, abelWeight s R σ * heatBackward v σ (x, τ)) +
      (Real.Gamma s)⁻¹ * ∫ δ in Set.Ioo 0 R,
        δ ^ (s - 1) * marchaudTail s (fun d ↦ heatBackward v d (x, τ)) δ := fun τ ↦
    marchaud_abel_representation hs₀ hs₁ hR₀ (fun δ _ ↦ abs_heatBackward_le hv_cont hv_bdd δ _)
      (fun δ₁ hδ₁ δ₂ hδ₂ ↦ abs_heatBackward_sub_le hv_cont hMxx hv_bdd hv_t hv_xsmooth hv_xx
        hδ₁ hδ₂ (x, τ))
  have hg_contOn : ∀ τ, ContinuousOn (fun δ : ℝ ↦ heatBackward v δ (x, τ)) (Set.Ioi 0) :=
    fun τ ↦ (continuousOn_heatBackward_Ioi_prod hv_cont hMu hv_bdd).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hδ ↦ ⟨mem_univ _, hδ⟩
  set w : ℝ → ℝ := abelWeight s R
  have hw_int : IntegrableOn w (Set.Ioi R) volume := integrableOn_abelWeight hs₀ hs₁ hR₀
  have hwg_int : ∀ τ, IntegrableOn (fun σ ↦ w σ * heatBackward v σ (x, τ)) (Set.Ioi R) volume :=
    fun τ ↦ integrableOn_abelWeight_mul hs₀ hs₁ hR₀ ((hg_contOn τ).mono (Ioi_subset_Ioi hR₀.le))
      fun σ _ ↦ abs_heatBackward_le hv_cont hv_bdd σ (x, τ)
  have hpre_add : (Homeomorph.addRight h) ⁻¹' Set.Ioi (R + h) = Set.Ioi R := by
    ext σ; simp [Homeomorph.addRight]
  have hmp_add : MeasurePreserving (Homeomorph.addRight h) (volume.restrict (Set.Ioi R))
      (volume.restrict (Set.Ioi (R + h))) :=
    hpre_add ▸ (measurePreserving_add_right volume h).restrict_preimage measurableSet_Ioi
  have hw_shift_int : IntegrableOn (fun σ ↦ w (σ + h)) (Set.Ioi R) volume :=
    (hmp_add.integrable_comp_emb (Homeomorph.addRight h).measurableEmbedding).mpr
      (hw_int.mono_set (Ioi_subset_Ioi (by linarith : R ≤ R + h)))
  have hwg_shift_int : IntegrableOn (fun σ ↦ w (σ + h) * g₂ (σ + h)) (Set.Ioi R) volume :=
    (hmp_add.integrable_comp_emb (Homeomorph.addRight h).measurableEmbedding).mpr
      ((hwg_int t₂).mono_set (Ioi_subset_Ioi (by linarith : R ≤ R + h)))
  have hw_g2s_int : IntegrableOn (fun σ ↦ w σ * g₂ (σ + h)) (Set.Ioi R) volume :=
    integrableOn_abelWeight_mul hs₀ hs₁ hR₀ ((hg_contOn t₂).comp
      (continuousOn_id.add continuousOn_const) fun _ hσ ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hσ]))
      fun σ _ ↦ abs_heatBackward_le hv_cont hv_bdd (σ + h) (x, t₂)
  have hs1 : IntegrableOn (fun σ ↦ (w (σ + h) - w σ) * g₂ (σ + h)) (Set.Ioi R) volume :=
    (hwg_shift_int.sub hw_g2s_int).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hs2 : IntegrableOn (fun σ ↦ w σ * (g₂ (σ + h) - g₁ σ)) (Set.Ioi R) volume :=
    (hw_g2s_int.sub (hwg_int t₁)).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hu_split : Set.Ioc R (R + h) ∪ Set.Ioi (R + h) = Set.Ioi R :=
    Ioc_union_Ioi_eq_Ioi (by linarith)
  have hsplit_w2 : (∫ τ in Set.Ioi R, w τ * g₂ τ) =
      (∫ τ in Set.Ioo R (R + h), w τ * g₂ τ) + ∫ σ in Set.Ioi R, w (σ + h) * g₂ (σ + h) := by
    have hshift2 := (hmp_add.integral_comp (Homeomorph.addRight h).measurableEmbedding
      (fun τ : ℝ ↦ w τ * g₂ τ)).symm
    simp only [Homeomorph.coe_addRight] at hshift2; dsimp only [g₂] at hshift2 ⊢
    conv_lhs => rw [← hu_split, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hwg_int t₂).mono_set (hu_split ▸ subset_union_left))
      ((hwg_int t₂).mono_set (hu_split ▸ subset_union_right)),
      integral_Ioc_eq_integral_Ioo, hshift2]
  have houter_diff : (∫ τ in Set.Ioi R, w τ * g₂ τ) - (∫ σ in Set.Ioi R, w σ * g₁ σ) =
      (∫ τ in Set.Ioo R (R + h), w τ * g₂ τ) +
        (∫ σ in Set.Ioi R, (w (σ + h) - w σ) * g₂ (σ + h)) +
        (∫ σ in Set.Ioi R, w σ * (g₂ (σ + h) - g₁ σ)) := by
    rw [hsplit_w2, add_sub_assoc, add_assoc]; congr 1; dsimp only [g₁, g₂] at hs1 hs2 ⊢
    rw [← integral_add hs1 hs2, ← integral_sub hwg_shift_int (hwg_int t₁)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hw_Ioo_bd : Mu * ∫ τ in Set.Ioo R (R + h), w τ ≤ Mu * c_w * h ^ γ := by
    have hpow_R : (h / R) ^ (1 - s) = h ^ ((1 - s) / 2) := by
      rw [hdiv, ← Real.rpow_mul hh₀.le, show (1 / 2 : ℝ) * (1 - s) = (1 - s) / 2 by ring]
    calc Mu * ∫ τ in Set.Ioo R (R + h), w τ
        ≤ Mu * (c_w * (h / R) ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left (integral_abelWeight_Ioo_le hs₀ hs₁ hR₀ hh₀) hMu
      _ = Mu * c_w * h ^ ((1 - s) / 2) := by rw [hpow_R]; ring
      _ ≤ Mu * c_w * h ^ γ := mul_le_mul_of_nonneg_left hp_1ms (by positivity)
  have hterm1 : |∫ τ in Set.Ioo R (R + h), w τ * g₂ τ| ≤ Mu * c_w * h ^ γ :=
    abs_integral_le_integral_abs.trans ((setIntegral_mono_on
      ((hwg_int t₂).mono_set Ioo_subset_Ioi_self).abs
      ((hw_int.mono_set Ioo_subset_Ioi_self).const_mul Mu) measurableSet_Ioo fun τ hτ ↦ by
        have hwn := abelWeight_nonneg hs₀ hs₁ hR₀.le hτ.1
        rw [abs_mul, abs_of_nonneg hwn, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_heatBackward_le hv_cont hv_bdd τ (x, t₂)) hwn
      ).trans ((integral_const_mul _ _).trans_le hw_Ioo_bd))
  have hterm2 : |∫ σ in Set.Ioi R, (w (σ + h) - w σ) * g₂ (σ + h)| ≤ Mu * c_w * h ^ γ := by
    have hw_diff_eq : (∫ σ in Set.Ioi R, (w σ - w (σ + h))) = ∫ τ in Set.Ioo R (R + h), w τ := by
      have h1 : (∫ σ in Set.Ioi R, w σ) =
          (∫ τ in Set.Ioo R (R + h), w τ) + ∫ τ in Set.Ioi (R + h), w τ := by
        rw [← hu_split, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hw_int.mono_set (hu_split ▸ subset_union_left))
          (hw_int.mono_set (hu_split ▸ subset_union_right)), integral_Ioc_eq_integral_Ioo]
      have h2 := (hmp_add.integral_comp (Homeomorph.addRight h).measurableEmbedding w).symm
      simp only [Homeomorph.coe_addRight] at h2
      rw [integral_sub hw_int hw_shift_int, ← h2]; linarith
    have hdom_w : IntegrableOn (fun σ ↦ Mu * (w σ - w (σ + h))) (Set.Ioi R) volume :=
      ((hw_int.sub hw_shift_int).const_mul Mu).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hs1.abs hdom_w
      measurableSet_Ioi fun σ hσ ↦ by
        have hle := abelWeight_antitone hs₀ hs₁ hR₀ hσ
          (mem_Ioi.mpr (by linarith [mem_Ioi.mp hσ] : R < σ + h)) (by linarith : σ ≤ σ + h)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_heatBackward_le hv_cont hv_bdd (σ + h) (x, t₂)) (sub_nonneg.mpr hle)).trans ?_)
    rw [integral_const_mul, hw_diff_eq]; exact hw_Ioo_bd
  have hterm3 : |∫ σ in Set.Ioi R, w σ * (g₂ (σ + h) - g₁ σ)| ≤ Mu * heatSubL1Const E * h ^ γ := by
    have hpt : ∀ σ ∈ Set.Ioi R, |g₂ (σ + h) - g₁ σ| ≤ Mu * heatSubL1Const E * h ^ (1 / 2 : ℝ) := by
      intro σ hσ
      have hσp : 0 < σ := hR₀.trans hσ; have hσhp : 0 < σ + h := add_pos hσp hh₀
      have hteq : t₂ - (σ + h) = t₁ - σ := by dsimp [h]; ring
      have hi_b : Integrable (fun y : E ↦ TauCeti.heatKernel (σ + h) y * v (x - y, t₂ - (σ + h)))
          volume := by
        have hv_c : Continuous (fun y : E ↦ v (x - y, t₂ - (σ + h))) :=
          hv_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
        refine ((TauCeti.integrable_heatKernel (E := E) hσhp).const_mul Mu).mono'
          ((TauCeti.contDiff_heatKernel (k := 0) (σ + h)).continuous.mul hv_c).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hσhp y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_bdd _) (TauCeti.heatKernel_pos hσhp y).le
      have hi_a : Integrable (fun y : E ↦ TauCeti.heatKernel σ y * v (x - y, t₁ - σ)) volume := by
        have hv_c : Continuous (fun y : E ↦ v (x - y, t₁ - σ)) :=
          hv_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
        refine ((TauCeti.integrable_heatKernel (E := E) hσp).const_mul Mu).mono'
          ((TauCeti.contDiff_heatKernel (k := 0) σ).continuous.mul hv_c).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hσp y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_bdd _) (TauCeti.heatKernel_pos hσp y).le
      have hdiff_eq : g₂ (σ + h) - g₁ σ = ∫ y : E,
          (TauCeti.heatKernel (σ + h) y - TauCeti.heatKernel σ y) * v (x - y, t₁ - σ) := by
        dsimp only [g₂, g₁]; rw [heatBackward_pos v hσhp, heatBackward_pos v hσp, ← integral_sub
          hi_b hi_a]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by rw [hteq]; ring)
      have hi_prod : Integrable (fun y : E ↦
          (TauCeti.heatKernel (σ + h) y - TauCeti.heatKernel σ y) * v (x - y, t₁ - σ)) volume :=
        (hi_b.sub hi_a).congr (Eventually.of_forall fun _ ↦ by
          simp only [Pi.sub_apply]; rw [hteq]; ring)
      have hR1 : R < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hh_lt)
      have hrhs : heatSubL1Const E * (σ + h - σ) * σ⁻¹ ≤ heatSubL1Const E * h ^ (1 / 2 : ℝ) := by
        rw [add_sub_cancel_left]
        exact (mul_le_mul_of_nonneg_left (inv_anti₀ hR₀ hσ.le) (mul_nonneg (heatSubL1Const_pos E).le
          hh₀.le)).trans_eq (by rw [mul_assoc, ← div_eq_mul_inv, hdiv])
      refine hdiff_eq ▸ abs_integral_le_integral_abs.trans ((integral_mono hi_prod.abs
        (((TauCeti.integrable_heatKernel (E := E) hσhp).sub
          (TauCeti.integrable_heatKernel (E := E) hσp)).abs.const_mul Mu) fun y ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hv_bdd _) (abs_nonneg _)).trans
        ((integral_const_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
          ((integral_abs_heatKernel_sub_le hσp (by linarith)
            (by nlinarith [Real.sq_sqrt hh₀.le, hR1, hσ.le])).trans hrhs) hMu).trans_eq
          (by ring))))
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hs2.abs (hw_int.const_mul _)
      measurableSet_Ioi fun σ hσ ↦ by
        have hwn := abelWeight_nonneg hs₀ hs₁ hR₀.le hσ
        rw [abs_mul, abs_of_nonneg hwn, mul_comm]
        exact mul_le_mul_of_nonneg_right (hpt σ hσ) hwn).trans ?_)
    rw [integral_const_mul, integral_abelWeight_eq_one hs₀ hs₁ hR₀, mul_one]
    exact mul_le_mul_of_nonneg_left hp_half (mul_nonneg hMu (heatSubL1Const_pos E).le)
  have hm_eq : ∀ τ, ∀ {δ : ℝ}, 0 < δ → marchaudTail s (fun d ↦ heatBackward v d (x, τ)) δ =
      heatBackward (masterOperator s v) δ (x, τ) := fun τ {_} hδ ↦
    marchaudTail_heatBackward_eq hs₀ hs₁ hv_smooth hMu hMt hMxx hv_bdd hv_t hv_xx hδ (x, τ)
  have hi_pow : IntegrableOn (fun δ : ℝ ↦ δ ^ (s - 1)) (Set.Ioo 0 R) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1))).mono_set
      Ioo_subset_Ioc_self
  have hhi : ∀ τ, IntegrableOn (fun δ ↦ δ ^ (s - 1) * marchaudTail s (fun d ↦ heatBackward v d
      (x, τ)) δ) (Set.Ioo 0 R) volume := fun τ ↦ (hi_pow.const_mul MF).mono'
    (((continuousOn_id.rpow_const (s := Set.Ioo (0 : ℝ) R) fun _ hδ ↦ Or.inl hδ.1.ne').mul
      (((continuousOn_heatBackward_Ioi_prod hF_cont hMF hFv_bdd).comp
        (continuousOn_const.prodMk continuousOn_id :
          ContinuousOn (fun δ : ℝ ↦ ((x, τ), δ)) (Set.Ioo 0 R)) fun _ hδ ↦ ⟨mem_univ _, hδ.1⟩).congr
        fun _ hδ ↦ hm_eq τ hδ.1)).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun δ hδ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _), hm_eq τ hδ.1,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_heatBackward_le hF_cont hFv_bdd δ (x, τ))
        (Real.rpow_nonneg hδ.1.le _)))
  have hterm4 : |(Real.Gamma s)⁻¹ * ∫ δ in Set.Ioo 0 R,
        δ ^ (s - 1) * (marchaudTail s g₂ δ - marchaudTail s g₁ δ)| ≤
      (2 * MF / (s * Real.Gamma s)) * h ^ γ := by
    have hi_lhs : IntegrableOn (fun δ ↦ δ ^ (s - 1) * (marchaudTail s g₂ δ - marchaudTail s g₁ δ))
        (Set.Ioo 0 R) volume := ((hhi t₂).sub (hhi t₁)).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo
    have hRs : R ^ s = h ^ (s / 2) := by
      rw [show R = h ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow h, ← Real.rpow_mul hh₀.le]; congr 1; ring
    have hint_pow : ∫ δ in Set.Ioo (0 : ℝ) R, δ ^ (s - 1) = R ^ s / s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR₀.le,
        integral_rpow (Or.inl (by linarith : -1 < s - 1)), show s - 1 + 1 = s by ring,
        Real.zero_rpow hs₀.ne', sub_zero]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hgam_pos.le)]
    refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (setIntegral_mono_on
      hi_lhs.abs (hi_pow.const_mul (2 * MF)) measurableSet_Ioo fun δ hδ ↦ by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _), mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_two_mul
          ((hm_eq t₂ hδ.1).symm ▸ abs_heatBackward_le hF_cont hFv_bdd δ (x, t₂))
          ((hm_eq t₁ hδ.1).symm ▸ abs_heatBackward_le hF_cont hFv_bdd δ (x, t₁)))
          (Real.rpow_nonneg hδ.1.le _))) (inv_nonneg.mpr hgam_pos.le)).trans ?_
    rw [integral_const_mul, hint_pow, hRs]
    exact (by ring : (Real.Gamma s)⁻¹ * (2 * MF * (h ^ (s / 2) / s)) =
      2 * MF / (s * Real.Gamma s) * h ^ (s / 2)) ▸ mul_le_mul_of_nonneg_left hp_s (by positivity)
  have hinner_diff : (Real.Gamma s)⁻¹ * ∫ δ in Set.Ioo 0 R,
        δ ^ (s - 1) * (marchaudTail s g₂ δ - marchaudTail s g₁ δ) =
      (Real.Gamma s)⁻¹ * (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s g₂ δ) -
        (Real.Gamma s)⁻¹ * (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s g₁ δ) := by
    rw [show (fun δ ↦ δ ^ (s - 1) * (marchaudTail s g₂ δ - marchaudTail s g₁ δ)) =
        fun δ ↦ δ ^ (s - 1) * marchaudTail s g₂ δ - δ ^ (s - 1) * marchaudTail s g₁ δ from
        funext fun _ ↦ by ring, integral_sub (hhi t₂) (hhi t₁), mul_sub]
  rw [← heatBackward_zero v (x, t₂), ← heatBackward_zero v (x, t₁), hg_rep t₂, hg_rep t₁]
  dsimp only [g₁, g₂] at houter_diff hinner_diff ⊢
  rw [show ((∫ σ in Set.Ioi R, w σ * heatBackward v σ (x, t₂)) + (Real.Gamma s)⁻¹ *
      (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s (fun d ↦ heatBackward v d (x, t₂)) δ)) -
      ((∫ σ in Set.Ioi R, w σ * heatBackward v σ (x, t₁)) + (Real.Gamma s)⁻¹ *
      (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s (fun d ↦ heatBackward v d (x, t₁)) δ)) =
      ((∫ σ in Set.Ioi R, w σ * heatBackward v σ (x, t₂)) -
        (∫ σ in Set.Ioi R, w σ * heatBackward v σ (x, t₁))) +
      ((Real.Gamma s)⁻¹ * (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) *
        marchaudTail s (fun d ↦ heatBackward v d (x, t₂)) δ) -
        (Real.Gamma s)⁻¹ * (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) *
        marchaudTail s (fun d ↦ heatBackward v d (x, t₁)) δ)) by ring,
    houter_diff, ← hinner_diff]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _) |>.trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans
    ((add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4).trans_eq (by ring))

/-- **Uniform global temporal Hölder modulus for bounded master-operator profiles**:
for `s ∈ (0, 1)` and bounds `Mu, MF ≥ 0`, set `γ := min (s / 2) ((1 - s) / 2) > 0`. There exists
a constant `L ≥ 0` depending only on `E`, `s`, `Mu`, and `MF` such that for every `α > s` and
every `u : E × ℝ → ℝ` in `ParabolicHolder.IsLocalParabolicHolder α Set.univ` with `|u| ≤ Mu` and
`|masterOperator s u| ≤ MF` globally on `E × ℝ`,
`|u (x, t₂) - u (x, t₁)| ≤ L * |t₂ - t₁| ^ γ` for all `x : E` and `t₁, t₂ : ℝ`. -/
theorem exists_uniform_temporal_modulus_of_bdd_masterOperator
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF) :
    ∃ L ≥ 0, ∀ {α : ℝ}, s < α → ∀ {u : E × ℝ → ℝ},
      ParabolicHolder.IsLocalParabolicHolder α Set.univ u →
      (∀ p : E × ℝ, |u p| ≤ Mu) → (∀ p : E × ℝ, |masterOperator s u p| ≤ MF) →
      ∀ x : E, ∀ t₁ t₂ : ℝ,
        |u (x, t₂) - u (x, t₁)| ≤ L * |t₂ - t₁| ^ min (s / 2) ((1 - s) / 2) := by
  set c_w : ℝ := ((Real.Gamma s * Real.Gamma (1 - s)) * (1 - s))⁻¹
  set L : ℝ := max (2 * Mu) (2 * Mu * c_w + Mu * heatSubL1Const E + 2 * MF / (s * Real.Gamma s))
  have := Real.Gamma_pos_of_pos hs₀; have := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  set γ : ℝ := min (s / 2) ((1 - s) / 2)
  have hγ_pos : 0 < γ := lt_min (half_pos hs₀) (half_pos (sub_pos.mpr hs₁))
  refine ⟨L, le_max_of_le_left (by positivity), fun {α} hα {u} hu_loc hu_bdd hF_bdd ↦ ?_⟩
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  suffices hlt : ∀ x : E, ∀ a b : ℝ, a < b → |u (x, b) - u (x, a)| ≤ L * (b - a) ^ γ by
    intro x t₁ t₂; rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · rw [abs_of_pos (sub_pos.mpr h12)]; exact hlt x t₁ t₂ h12
    · simp [Real.zero_rpow hγ_pos.ne']
    · rw [abs_sub_comm (u (x, t₂)), abs_sub_comm t₂ t₁, abs_of_pos (sub_pos.mpr h21)]
      exact hlt x t₂ t₁ h21
  intro x a b hab
  by_cases hge : 1 ≤ b - a
  · exact (abs_sub_le_two_mul (hu_bdd _) (hu_bdd _)).trans ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hge hγ_pos.le)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (sub_pos.mpr hab).le _)))
  · push Not at hge
    let φ : ℕ → ContDiffBump (0 : E × ℝ) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
    have hlim : Tendsto (fun k : ℕ ↦
        |MeasureTheory.convolution ((φ k).normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume
          (x, b) - MeasureTheory.convolution ((φ k).normed volume) u
          (ContinuousLinearMap.lsmul ℝ ℝ) volume (x, a)|) atTop (𝓝 |u (x, b) - u (x, a)|) :=
      ((ContDiffBump.convolution_tendsto_right_of_continuous (ContDiffBump.tendsto_rOut_shrinking
        zero_lt_one) hu_cont (x, b)).sub (ContDiffBump.convolution_tendsto_right_of_continuous
        (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hu_cont (x, a))).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hρ_out : (φ k).rOut ≤ 1 := by
      simpa [φ, ContDiffBump.rOut_shrinking] using div_le_self zero_le_one (by linarith :
        (1 : ℝ) ≤ (k : ℝ) + 1)
    obtain ⟨huk_sm, huk_bdd, Mt, Mxx, hMt, hMxx, huk_t, huk_xx⟩ :=
      exists_mollify_smooth_bounds hu_cont hMu hu_bdd (φ k)
    exact (heatBackward_marchaud_abel_sub_le hs₀ hs₁ huk_sm hMu hMF hMt hMxx huk_bdd
      (abs_masterOperator_mollify_le hs₀ hs₁ hα hu_loc hMu hu_bdd hF_bdd (φ k) hρ_out)
      huk_t huk_xx x hab hge).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (sub_pos.mpr hab).le _))

/-- **Uniform equicontinuity in time**: under the hypotheses of
`exists_uniform_temporal_modulus_of_bdd_masterOperator`, the family of temporal slices
`fun (x : E) (t : ℝ) ↦ u (x, t)` is uniformly equicontinuous on `ℝ`. -/
theorem uniformContinuous_time_of_bdd_masterOperator
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α) {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF)
    (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu) (hF_bdd : ∀ p : E × ℝ, |masterOperator s u p| ≤ MF) :
    UniformEquicontinuous (fun (x : E) (t : ℝ) ↦ u (x, t)) := by
  obtain ⟨L, hL₀, hL⟩ :=
    exists_uniform_temporal_modulus_of_bdd_masterOperator (E := E) hs₀ hs₁ hMu hMF
  set γ : ℝ := min (s / 2) ((1 - s) / 2)
  have hγ_pos : 0 < γ := lt_min (half_pos hs₀) (half_pos (sub_pos.mpr hs₁))
  rw [Metric.uniformEquicontinuous_iff]; intro ε hε
  have hq : 0 < ε / (2 * (L + 1)) := div_pos hε (by positivity)
  refine ⟨(ε / (2 * (L + 1))) ^ (1 / γ), Real.rpow_pos_of_pos hq _, fun t₁ t₂ ht x ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have hpow : ((ε / (2 * (L + 1))) ^ (1 / γ)) ^ γ = ε / (2 * (L + 1)) := by
    rw [← Real.rpow_mul hq.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
  exact ((hL hα hu_loc hu_bdd hF_bdd x t₂ t₁).trans ((mul_le_mul (by linarith : L ≤ L + 1)
    (Real.rpow_le_rpow (abs_nonneg _) ht.le hγ_pos.le) (Real.rpow_nonneg (abs_nonneg _) γ)
    (by linarith : 0 ≤ L + 1)).trans_eq
    (by rw [hpow]; field_simp [(by positivity : 2 * (L + 1) ≠ 0)]))).trans_lt (half_lt_self hε)

/-- **Joint space-time uniform continuity**: every bounded function `u : E × ℝ → ℝ` in
`ParabolicHolder.IsLocalParabolicHolder α Set.univ` (`s < α`) with globally bounded
`masterOperator s u` is jointly uniformly continuous on `E × ℝ`. -/
theorem uniformContinuous_of_bdd_masterOperator
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α) {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF)
    (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu) (hF_bdd : ∀ p : E × ℝ, |masterOperator s u p| ≤ MF) :
    UniformContinuous u := by
  obtain ⟨Lx, hLx₀, hx_bd⟩ :=
    exists_uniform_spatial_holder_of_bdd_masterOperator (E := E) hs₀ hs₁ hMu hMF
  obtain ⟨Lt, hLt₀, ht_bd⟩ :=
    exists_uniform_temporal_modulus_of_bdd_masterOperator (E := E) hs₀ hs₁ hMu hMF
  set γ : ℝ := min (s / 2) ((1 - s) / 2)
  have hγ_pos : 0 < γ := lt_min (half_pos hs₀) (half_pos (sub_pos.mpr hs₁))
  rw [Metric.uniformContinuous_iff]; intro ε hε
  have hqx : 0 < ε / (4 * (Lx + 1)) := div_pos hε (by positivity)
  have hqt : 0 < ε / (4 * (Lt + 1)) := div_pos hε (by positivity)
  set δx : ℝ := (ε / (4 * (Lx + 1))) ^ (1 / s); set δt : ℝ := (ε / (4 * (Lt + 1))) ^ (1 / γ)
  refine ⟨min δx δt, lt_min (Real.rpow_pos_of_pos hqx _) (Real.rpow_pos_of_pos hqt _),
    fun {q₁ q₂} hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hq
  have hdx : ‖q₁.1 - q₂.1‖ < δx := by simpa [dist_eq_norm] using hq.1.1
  have hdt : |q₁.2 - q₂.2| < δt := by simpa [Real.dist_eq] using hq.2.2
  have hx_pow : δx ^ s = ε / (4 * (Lx + 1)) := by
    dsimp [δx]; rw [← Real.rpow_mul hqx.le, one_div_mul_cancel hs₀.ne', Real.rpow_one]
  have ht_pow : δt ^ γ = ε / (4 * (Lt + 1)) := by
    dsimp [δt]; rw [← Real.rpow_mul hqt.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
  have h1 : |u (q₁.1, q₁.2) - u (q₂.1, q₁.2)| ≤ ε / 4 :=
    (hx_bd hα hu_loc hu_bdd hF_bdd q₁.1 q₂.1 q₁.2).trans ((mul_le_mul (by linarith : Lx ≤ Lx + 1)
      (Real.rpow_le_rpow (norm_nonneg _) hdx.le hs₀.le) (Real.rpow_nonneg (norm_nonneg _) s)
      (by linarith : 0 ≤ Lx + 1)).trans_eq
      (by rw [hx_pow]; field_simp [(by positivity : 4 * (Lx + 1) ≠ 0)]))
  have h2 : |u (q₂.1, q₁.2) - u (q₂.1, q₂.2)| ≤ ε / 4 :=
    (ht_bd hα hu_loc hu_bdd hF_bdd q₂.1 q₂.2 q₁.2).trans ((mul_le_mul (by linarith : Lt ≤ Lt + 1)
      (Real.rpow_le_rpow (abs_nonneg _) hdt.le hγ_pos.le) (Real.rpow_nonneg (abs_nonneg _) γ)
      (by linarith : 0 ≤ Lt + 1)).trans_eq
      (by rw [ht_pow]; field_simp [(by positivity : 4 * (Lt + 1) ≠ 0)]))
  rw [Real.dist_eq, show u q₁ - u q₂ =
    (u (q₁.1, q₁.2) - u (q₂.1, q₁.2)) + (u (q₂.1, q₁.2) - u (q₂.1, q₂.2)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_lt (by linarith)

/-- **Joint uniform equicontinuity of all space-time translates**: under the hypotheses of
`uniformContinuous_of_bdd_masterOperator`, the family `p ↦ (q ↦ u (q.1 + p.1, q.2 + p.2))` is
uniformly equicontinuous on `E × ℝ`. -/
theorem uniformEquicontinuous_translates_of_bdd_masterOperator
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α) {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF)
    (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu) (hF_bdd : ∀ p : E × ℝ, |masterOperator s u p| ≤ MF) :
    UniformEquicontinuous (fun (p q : E × ℝ) ↦ u (q.1 + p.1, q.2 + p.2)) := by
  have hu := Metric.uniformContinuous_iff.mp
    (uniformContinuous_of_bdd_masterOperator hs₀ hs₁ hα hu_loc hMu hMF hu_bdd hF_bdd)
  rw [Metric.uniformEquicontinuous_iff]; intro ε hε; obtain ⟨δ, hδ, hmod⟩ := hu ε hε
  refine ⟨δ, hδ, fun q₁ q₂ hq p ↦ hmod ?_⟩; simpa [Prod.dist_eq, dist_add_right] using hq

end TemporalModulus

/-! ### Base-Case Witnesses and Hypothesis Sharpness -/

section BaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every smooth compactly supported space-time function `η : E × ℝ → ℝ` is jointly uniformly
continuous on `E × ℝ`. -/
theorem uniformContinuous_of_contDiff_hasCompactSupport
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cpt : HasCompactSupport η) :
    UniformContinuous η := by
  obtain ⟨M₀, hM₀⟩ := hη_cpt.exists_bound_of_continuous hη_smooth.continuous
  obtain ⟨MF, hMF₀, hMF⟩ :=
    exists_bdd_masterOperator_of_contDiff_hasCompactSupport hs₀ hs₁ hη_smooth hη_cpt
  exact uniformContinuous_of_bdd_masterOperator hs₀ hs₁ hs₁
    (ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hη_smooth) (le_max_left 0 M₀)
    hMF₀ (fun p ↦ (Real.norm_eq_abs (η p)).symm.trans_le ((hM₀ p).trans (le_max_right 0 M₀))) hMF

/-- Over any finite-dimensional real inner product space `E`, there exists a non-constant smooth
compactly supported function `u : E × ℝ → ℝ` (`u (0, 0) = 1` and `u p = 0` at some point `p`)
jointly realizing all hypotheses and uniform continuity in
`uniformContinuous_of_bdd_masterOperator`. -/
theorem exists_nonconst_bdd_masterOperator_uniformContinuous {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ u : E × ℝ → ℝ, u (0, 0) = 1 ∧ (∃ p : E × ℝ, u p = 0) ∧
      ParabolicHolder.IsLocalParabolicHolder 1 Set.univ u ∧ (∀ p : E × ℝ, |u p| ≤ 1) ∧
      (∃ MF ≥ 0, ∀ p : E × ℝ, |masterOperator s u p| ≤ MF) ∧ UniformContinuous u := by
  obtain ⟨η₀, hη₀_smooth, hη₀_cpt, hη₀_tsupp, hη₀_Icc, hη₀_one⟩ :=
    exists_smooth_spacetime_cutoff (E := E)
  obtain ⟨MF, hMF₀, hMF⟩ :=
    exists_bdd_masterOperator_of_contDiff_hasCompactSupport hs₀ hs₁ hη₀_smooth hη₀_cpt
  have hzero : η₀ ((0 : E), (2 : ℝ)) = 0 := by
    by_contra hne
    have hmem := (hη₀_tsupp (subset_tsupport η₀ (Function.mem_support.mpr hne))).2
    rw [mem_Ioo] at hmem; linarith
  exact ⟨η₀, hη₀_one (0, 0) ⟨Metric.mem_ball_self (by norm_num), by norm_num⟩,
    ⟨((0 : E), (2 : ℝ)), hzero⟩,
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hη₀_smooth,
    fun p ↦ abs_le.mpr ⟨by linarith [(hη₀_Icc p).1], (hη₀_Icc p).2⟩,
    ⟨MF, hMF₀, hMF⟩, uniformContinuous_of_contDiff_hasCompactSupport hs₀ hs₁ hη₀_smooth hη₀_cpt⟩

end BaseCases

section Sharpness

/-- The bounded smooth purely temporal oscillating profile `p ↦ Real.sin (p.2 ^ 2)` on `ℝ × ℝ`
belongs to `ParabolicHolder.IsLocalParabolicHolder α Set.univ` for every `α > 0`. -/
theorem isLocalParabolicHolder_sin_time_sq {α : ℝ} (hα : 0 < α) :
    ParabolicHolder.IsLocalParabolicHolder α Set.univ (fun p : ℝ × ℝ ↦ Real.sin (p.2 ^ 2)) :=
  ParabolicHolder.IsLocalParabolicHolder.of_contDiff hα
    (Real.contDiff_sin.comp (contDiff_snd.pow 2))

/-- **Hypothesis sharpness (`not_uniformContinuous_sin_time_sq`)**: `(x, t) ↦ Real.sin (t ^ 2)`
is not uniformly continuous on `ℝ × ℝ`. -/
theorem not_uniformContinuous_sin_time_sq :
    ¬ UniformContinuous (fun p : ℝ × ℝ ↦ Real.sin (p.2 ^ 2)) := by
  intro hunif; obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hunif 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.pi / (2 * δ)) ^ 2 / (2 * Real.pi))
  have hpi := Real.pi_pos
  have hsqrt_gt : Real.pi / (2 * δ) < √(2 * Real.pi * k) :=
    Real.lt_sqrt_of_sq_lt (by linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk])
  set t₁ : ℝ := √(2 * Real.pi * k); set t₂ : ℝ := √(2 * Real.pi * k + Real.pi / 2)
  have ht₂_ge : t₁ ≤ t₂ := Real.sqrt_le_sqrt (by linarith [Real.pi_div_two_pos])
  have hsum_pos : 0 < t₂ + t₁ := by positivity
  have hdiff_mul : (t₂ - t₁) * (t₂ + t₁) = Real.pi / 2 := by
    dsimp only [t₁, t₂]
    calc (t₂ - t₁) * (t₂ + t₁) = t₂ ^ 2 - t₁ ^ 2 := by ring
      _ = Real.pi / 2 := by dsimp [t₁, t₂]; rw [Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]; ring
  have hdist_lt : dist ((0 : ℝ), t₂) ((0 : ℝ), t₁) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₂_ge),
      max_eq_right (sub_nonneg.mpr ht₂_ge), (eq_div_iff hsum_pos.ne').mpr hdiff_mul,
      div_lt_iff₀ hsum_pos]
    have h1 : Real.pi < t₁ * (2 * δ) := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hsqrt_gt
    nlinarith [Real.sqrt_nonneg (2 * Real.pi * k)]
  have hval := hmod hdist_lt
  have hs1 : Real.sin (t₁ ^ 2) = 0 := by
    rw [show t₁ ^ 2 = 0 + ↑k * (2 * Real.pi) by dsimp [t₁]; rw [Real.sq_sqrt (by positivity)]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hs2 : Real.sin (t₂ ^ 2) = 1 := by
    rw [show t₂ ^ 2 = Real.pi / 2 + ↑k * (2 * Real.pi) by
        dsimp [t₂]; rw [Real.sq_sqrt (by positivity)]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  rw [Real.dist_eq, hs2, hs1] at hval; norm_num at hval

/-- Consequently, for every `s ∈ (0, 1)` and `MF ≥ 0`, `masterOperator s` applied to
`q ↦ Real.sin (q.2 ^ 2)` is not globally bounded by `MF` on `ℝ × ℝ`. -/
theorem not_bdd_masterOperator_sin_time_sq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {MF : ℝ} (hMF : 0 ≤ MF) :
    ¬ ∀ p : ℝ × ℝ, |masterOperator s (fun q : ℝ × ℝ ↦ Real.sin (q.2 ^ 2)) p| ≤ MF :=
  fun hF ↦ not_uniformContinuous_sin_time_sq (uniformContinuous_of_bdd_masterOperator (E := ℝ)
    hs₀ hs₁ hs₁ (isLocalParabolicHolder_sin_time_sq zero_lt_one) zero_le_one hMF
    (fun _ ↦ Real.abs_sin_le_one _) hF)

end Sharpness

end FractionalHeat
