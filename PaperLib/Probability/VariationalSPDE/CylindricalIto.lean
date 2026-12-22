module

public import PaperLib.Probability.VariationalSPDE.CylindricalQuadVar
public import PaperLib.Probability.VariationalSPDE.ItoEnergy

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hilbert-Space Itô Squared-Norm Formula for Cylindrical SPDEs

Builds on `CylindricalQuadVar` and `ItoEnergy` to establish the pathwise and expected Itô
squared-norm identities for Hilbert-space semimartingales driven by a cylindrical Hilbert–Schmidt
Wiener integral:

1. `ProbabilityTheory.ito_norm_sq_hilbert`: for `Y_t = Y_0 + ∫_0^t b_s ds + I_t` in `H`,
   `‖Y_t‖^2 = ‖Y_0‖^2 + 2 ∫_0^t ⟪b_s, Y_s⟫ ds + 2 M_t + ∫_0^t ‖Φ_s‖_HS^2 ds`
   on `[0, T]`.
2. `ProbabilityTheory.integral_norm_sq_hilbert`: expected squared-norm identity at every `t ≤ T`.
3. `ProbabilityTheory.integral_exp_neg_mul_norm_sq_hilbert`: constant-rate exponentially weighted
   expected Itô identity on `[0, T]`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology ProbabilityTheory

namespace ProbabilityTheory

section HilbertIto

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_innerSL_eq_ito (x : H) : ‖innerSL ℝ x‖ = ‖x‖ := by
  have heq : innerSL ℝ x = InnerProductSpace.toDual ℝ H x := rfl
  rw [heq, (InnerProductSpace.toDual ℝ H).norm_map]

private lemma dyadic_pt_le (t : ℝ≥0) {m a b : ℕ} (hab : a ≤ b) :
    (a : ℝ≥0) / (2 ^ m : ℝ≥0) * t ≤ (b : ℝ≥0) / (2 ^ m : ℝ≥0) * t :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le) zero_le

private lemma dyadic_pt_le_end (t : ℝ≥0) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t ≤ t := by
  have h1 : (k : ℝ≥0) / (2 ^ m : ℝ≥0) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 zero_le

private lemma dyadic_pt_end (t : ℝ≥0) (m : ℕ) :
    ((2 ^ m : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0) * t = t := by
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero m two_ne_zero), one_mul]

private lemma dyadic_step_sub (t : ℝ≥0) (m k : ℕ) :
    (((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ) -
      (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ) = (t : ℝ) / (2 : ℝ) ^ m := by
  push_cast; ring

private lemma tendsto_dyadic_step_zero (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
  have hpow0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
  simpa only [div_eq_mul_inv, mul_zero] using hpow0.const_mul (t : ℝ)

private lemma setIntegral_Icc_eq_sum_dyadic_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ≥0}
    (hf : IntegrableOn f (Icc (0 : ℝ) t)) (m : ℕ) :
    ∫ u in Icc (0 : ℝ) t, f u =
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ u in Ioc (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ)
          ((((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ)), f u := by
  let s : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t
  have hrec : ∀ j ≤ 2 ^ m, ∫ u in Ioc (0 : ℝ) (s j : ℝ), f u =
      ∑ k ∈ Finset.range j, ∫ u in Ioc (s k : ℝ) (s (k + 1) : ℝ), f u := by
    intro j hj
    induction j with
    | zero => simp [s]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj)]
      have hle1 : (0 : ℝ) ≤ (s j : ℝ) := (s j).val_nonneg
      have hle2 : (s j : ℝ) ≤ (s (j + 1) : ℝ) :=
        NNReal.coe_le_coe.mpr (dyadic_pt_le t (m := m) (Nat.le_succ j))
      have hle3 : (s (j + 1) : ℝ) ≤ (t : ℝ) :=
        NNReal.coe_le_coe.mpr (dyadic_pt_le_end t hj)
      rw [← Ioc_union_Ioc_eq_Ioc hle1 hle2]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hle2.trans hle3))))
        (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hle1 hle3)))
  rw [integral_Icc_eq_integral_Ioc]
  simpa only [s, dyadic_pt_end] using hrec (2 ^ m) le_rfl

private lemma continuousOn_setIntegral_Icc_nnreal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ≥0} {g : ℝ → E}
    (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t, g s) (Iic T) := by
  have hInt : IntervalIntegrable g volume (0 : ℝ) (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.val_nonneg).mpr hg
  have hcontR : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Icc (0 : ℝ) T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hInt
      (left_mem_uIcc (a := (0 : ℝ)) (b := (T : ℝ)))
    rwa [uIcc_of_le (NNReal.coe_nonneg T)] at h
  have hcomp : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s) (Iic T) :=
    hcontR.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.val_nonneg, by exact_mod_cast ht⟩
  refine hcomp.congr fun t _ ↦ ?_
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

omit [CompleteSpace H] in
private lemma integrableOn_inner_of_continuousOn {T : ℝ≥0} {b y : ℝ≥0 → H}
    (hb : IntegrableOn (fun s : ℝ ↦ b s.toNNReal) (Icc (0 : ℝ) T))
    (hy : ContinuousOn y (Iic T)) :
    IntegrableOn (fun s : ℝ ↦ ⟪b s.toNNReal, y s.toNNReal⟫_ℝ) (Icc (0 : ℝ) T) := by
  let S : ℝ := sSup ((fun r : ℝ≥0 ↦ ‖y r‖) '' Iic T)
  have hy_sm :
      AEStronglyMeasurable (fun s : ℝ ↦ y s.toNNReal) (volume.restrict (Icc (0 : ℝ) T)) :=
    (hy.comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
      Real.toNNReal_le_iff_le_coe.mpr hs.2).aestronglyMeasurable measurableSet_Icc
  refine (hb.norm.mul_const S).mono' (hb.aestronglyMeasurable.inner hy_sm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_sSup_image_Iic hsT hy) (norm_nonneg _))

private lemma exists_unique_dyadic_Ioc {t x : ℝ≥0} (m : ℕ) (hx0 : 0 < x) (hxt : x ≤ t) :
    ∃! k : ℕ, k < 2 ^ m ∧
      x ∈ Ioc ((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t)
        (((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t)) := by
  let s : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t
  let S : Finset ℕ := (Finset.range (2 ^ m + 1)).filter (fun j ↦ s j < x)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, s, Nat.cast_zero, zero_div, zero_mul]
    exact ⟨Nat.succ_pos _, hx0⟩
  let k := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hk_lt_x : s k < x := (Finset.mem_filter.mp hkS).2
  have hk_le : k ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkS).1)
  have hk_lt : k < 2 ^ m := by
    refine lt_of_le_of_ne hk_le fun h ↦ ?_
    have heq : s k = t := h ▸ dyadic_pt_end t m
    exact not_lt_of_ge hxt (heq ▸ hk_lt_x)
  have hx_le : x ≤ s (k + 1) := by
    by_contra hlt
    push Not at hlt
    have hk1S : k + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hk_lt), hlt⟩
    exact Nat.not_succ_le_self k (Finset.le_max' S (k + 1) hk1S)
  refine ⟨k, ⟨hk_lt, hk_lt_x, hx_le⟩, fun k' ⟨_, hk'1, hk'2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hk'2.trans (dyadic_pt_le t (Nat.succ_le_of_lt hlt))) hk_lt_x
  · exact not_lt_of_ge (hx_le.trans (dyadic_pt_le t (Nat.succ_le_of_lt hgt))) hk'1

private lemma tendsto_dyadic_drift_inner {T t : ℝ≥0} (ht : t ≤ T) {b y : ℝ≥0 → H}
    (hb : IntegrableOn (fun s : ℝ ↦ b s.toNNReal) (Icc (0 : ℝ) T))
    (hy : ContinuousOn y (Iic T)) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
        ⟪∫ u in Ioc (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ)
            ((((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ)), b u.toNNReal,
          y ((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t)⟫_ℝ)
      atTop (𝓝 (∫ u in Icc (0 : ℝ) t, ⟪b u.toNNReal, y u.toNNReal⟫_ℝ)) := by
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t
  have hb_t : IntegrableOn (fun u : ℝ ↦ b u.toNNReal) (Icc (0 : ℝ) t) :=
    hb.mono_set (Icc_subset_Icc_right (by exact_mod_cast ht))
  have hby_t :
      IntegrableOn (fun u : ℝ ↦ ⟪b u.toNNReal, y u.toNNReal⟫_ℝ) (Icc (0 : ℝ) t) :=
    (integrableOn_inner_of_continuousOn hb hy).mono_set
      (Icc_subset_Icc_right (by exact_mod_cast ht))
  let Bnorm : ℝ := ∫ u in Icc (0 : ℝ) t, ‖b u.toNNReal‖
  have hBnorm_nn : 0 ≤ Bnorm := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hunif : UniformContinuousOn y (Iic T) :=
    (isCompact_Iic_nnreal T).uniformContinuousOn_of_continuous hy
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (Bnorm + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη
  have hstep0 : Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_dyadic_step_zero t
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hstep0) δ hδ
  refine ⟨M, fun m hm ↦ ?_⟩
  have hstep_nn : (0 : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ m := div_nonneg t.val_nonneg (by positivity)
  have hstep_lt : (t : ℝ) / (2 : ℝ) ^ m < δ := by
    have h := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hstep_nn] at h
  rw [Real.dist_eq, setIntegral_Icc_eq_sum_dyadic_Ioc hby_t m, ← Finset.sum_sub_distrib]
  have hle_sum : |∑ k ∈ Finset.range (2 ^ m),
      (⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal, y (s m k)⟫_ℝ -
        ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ⟪b u.toNNReal, y u.toNNReal⟫_ℝ)| ≤
      η * Bnorm := by
    calc |∑ k ∈ Finset.range (2 ^ m),
          (⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal, y (s m k)⟫_ℝ -
            ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ⟪b u.toNNReal, y u.toNNReal⟫_ℝ)|
        ≤ ∑ k ∈ Finset.range (2 ^ m),
          |⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal, y (s m k)⟫_ℝ -
            ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ⟪b u.toNNReal, y u.toNNReal⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ m),
          ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), η * ‖b u.toNNReal‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
          have hsub : Ioc (s m k : ℝ) (s m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) t :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc (s m k).val_nonneg
              (NNReal.coe_le_coe.mpr (dyadic_pt_le_end t (Nat.succ_le_of_lt hk_lt))))
          have hb_k : IntegrableOn (fun u : ℝ ↦ b u.toNNReal)
              (Ioc (s m k : ℝ) (s m (k + 1) : ℝ)) := hb_t.mono_set hsub
          have hby_k : IntegrableOn (fun u : ℝ ↦ ⟪b u.toNNReal, y u.toNNReal⟫_ℝ)
              (Ioc (s m k : ℝ) (s m (k + 1) : ℝ)) := hby_t.mono_set hsub
          have hinner_comm :
              ⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal, y (s m k)⟫_ℝ =
                ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
                  ⟪b u.toNNReal, y (s m k)⟫_ℝ := by
            rw [real_inner_comm]
            have h := (innerSL ℝ (y (s m k))).integral_comp_comm hb_k
            simpa only [innerSL_apply_apply, real_inner_comm] using h.symm
          have hbk_y : IntegrableOn (fun u : ℝ ↦ ⟪b u.toNNReal, y (s m k)⟫_ℝ)
              (Ioc (s m k : ℝ) (s m (k + 1) : ℝ)) :=
            (hb_k.norm.mul_const ‖y (s m k)‖).mono'
              (hb_k.aestronglyMeasurable.inner aestronglyMeasurable_const)
              (Eventually.of_forall fun u ↦ by
                rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
          rw [hinner_comm, ← integral_sub hbk_y hby_k]
          calc |∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
                (⟪b u.toNNReal, y (s m k)⟫_ℝ - ⟪b u.toNNReal, y u.toNNReal⟫_ℝ)|
              ≤ ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
                |⟪b u.toNNReal, y (s m k)⟫_ℝ - ⟪b u.toNNReal, y u.toNNReal⟫_ℝ| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), η * ‖b u.toNNReal‖ := by
                refine setIntegral_mono_on (hbk_y.sub hby_k).abs (hb_k.norm.const_mul η)
                  measurableSet_Ioc fun u hu ↦ ?_
                rw [← inner_sub_right]
                have hu0 : 0 ≤ u := (s m k).val_nonneg.trans hu.1.le
                have huT : u.toNNReal ≤ T :=
                  (Real.toNNReal_le_iff_le_coe.mpr (hsub hu).2).trans ht
                have hskT : s m k ≤ T := (dyadic_pt_le_end t hk_lt.le).trans ht
                have hdist : dist (s m k) u.toNNReal < δ := by
                  rw [NNReal.dist_eq, Real.coe_toNNReal u hu0,
                    abs_of_nonpos (sub_nonpos.mpr hu.1.le), neg_sub]
                  exact (sub_le_sub_right hu.2 _).trans_lt (by rwa [dyadic_step_sub])
                have hy_dist : ‖y (s m k) - y u.toNNReal‖ < η := by
                  simpa only [dist_eq_norm] using hδ_unif (s m k) hskT u.toNNReal huT hdist
                calc |⟪b u.toNNReal, y (s m k) - y u.toNNReal⟫_ℝ|
                    ≤ ‖b u.toNNReal‖ * ‖y (s m k) - y u.toNNReal‖ :=
                      abs_real_inner_le_norm _ _
                  _ ≤ ‖b u.toNNReal‖ * η :=
                      mul_le_mul_of_nonneg_left hy_dist.le (norm_nonneg _)
                  _ = η * ‖b u.toNNReal‖ := mul_comm _ _
      _ = η * Bnorm := by
          simp_rw [integral_const_mul, ← Finset.mul_sum]
          rw [← setIntegral_Icc_eq_sum_dyadic_Ioc hb_t.norm m]
  calc |∑ k ∈ Finset.range (2 ^ m),
        (⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal, y (s m k)⟫_ℝ -
          ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ⟪b u.toNNReal, y u.toNNReal⟫_ℝ)|
      ≤ η * Bnorm := hle_sum
    _ < ε := by
        have h1 : η * Bnorm ≤ ε / 2 := by
          dsimp only [η]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith
        linarith

omit [CompleteSpace H] in
private lemma tendsto_dyadic_cross_term {T t : ℝ≥0} (ht : t ≤ T) {b y z : ℝ≥0 → H}
    (hb : IntegrableOn (fun s : ℝ ↦ b s.toNNReal) (Icc (0 : ℝ) T))
    (hy : ContinuousOn y (Iic T)) (hz : ContinuousOn z (Iic T)) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
        ⟪∫ u in Ioc (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ)
            ((((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t : ℝ≥0) : ℝ)), b u.toNNReal,
          (y ((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t) - y ((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t)) +
          (z ((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t) -
            z ((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t))⟫_ℝ)
      atTop (𝓝 0) := by
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t
  have hb_t : IntegrableOn (fun u : ℝ ↦ b u.toNNReal) (Icc (0 : ℝ) t) :=
    hb.mono_set (Icc_subset_Icc_right (by exact_mod_cast ht))
  let Bnorm : ℝ := ∫ u in Icc (0 : ℝ) t, ‖b u.toNNReal‖
  have hBnorm_nn : 0 ≤ Bnorm := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hunif_y : UniformContinuousOn y (Iic T) :=
    (isCompact_Iic_nnreal T).uniformContinuousOn_of_continuous hy
  have hunif_z : UniformContinuousOn z (Iic T) :=
    (isCompact_Iic_nnreal T).uniformContinuousOn_of_continuous hz
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (4 * (Bnorm + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δy, hδy, hy_u⟩ := Metric.uniformContinuousOn_iff.mp hunif_y η hη
  obtain ⟨δz, hδz, hz_u⟩ := Metric.uniformContinuousOn_iff.mp hunif_z η hη
  let δ : ℝ := min δy δz
  have hδ : 0 < δ := lt_min hδy hδz
  have hstep0 : Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_dyadic_step_zero t
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hstep0) δ hδ
  refine ⟨M, fun m hm ↦ ?_⟩
  have hstep_nn : (0 : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ m := div_nonneg t.val_nonneg (by positivity)
  have hstep_lt : (t : ℝ) / (2 : ℝ) ^ m < δ := by
    have h := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hstep_nn] at h
  rw [Real.dist_eq, sub_zero]
  have hle : |∑ k ∈ Finset.range (2 ^ m),
      ⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal,
        (y (s m (k + 1)) - y (s m k)) + (z (s m (k + 1)) - z (s m k))⟫_ℝ| ≤
      (2 * η) * Bnorm := by
    calc |∑ k ∈ Finset.range (2 ^ m),
          ⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal,
            (y (s m (k + 1)) - y (s m k)) + (z (s m (k + 1)) - z (s m k))⟫_ℝ|
        ≤ ∑ k ∈ Finset.range (2 ^ m),
          |⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal,
            (y (s m (k + 1)) - y (s m k)) + (z (s m (k + 1)) - z (s m k))⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ m),
          (2 * η) * ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ‖b u.toNNReal‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
          have hsk1T : s m (k + 1) ≤ T := (dyadic_pt_le_end t (Nat.succ_le_of_lt hk_lt)).trans ht
          have hskT : s m k ≤ T := (dyadic_pt_le_end t hk_lt.le).trans ht
          have hdist : dist (s m (k + 1)) (s m k) < δ := by
            rw [NNReal.dist_eq, dyadic_step_sub, abs_of_nonneg hstep_nn]
            exact hstep_lt
          have hy_lt : ‖y (s m (k + 1)) - y (s m k)‖ < η := by
            simpa only [dist_eq_norm] using
              hy_u (s m (k + 1)) hsk1T (s m k) hskT (hdist.trans_le (min_le_left _ _))
          have hz_lt : ‖z (s m (k + 1)) - z (s m k)‖ < η := by
            simpa only [dist_eq_norm] using
              hz_u (s m (k + 1)) hsk1T (s m k) hskT (hdist.trans_le (min_le_right _ _))
          have hnorm_sum : ‖(y (s m (k + 1)) - y (s m k)) +
              (z (s m (k + 1)) - z (s m k))‖ ≤ 2 * η := by
            have htri := norm_add_le (y (s m (k + 1)) - y (s m k)) (z (s m (k + 1)) - z (s m k))
            linarith
          calc |⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal,
                (y (s m (k + 1)) - y (s m k)) + (z (s m (k + 1)) - z (s m k))⟫_ℝ|
              ≤ ‖∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal‖ *
                ‖(y (s m (k + 1)) - y (s m k)) + (z (s m (k + 1)) - z (s m k))‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ (∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ‖b u.toNNReal‖) * (2 * η) :=
                mul_le_mul (norm_integral_le_integral_norm _) hnorm_sum (norm_nonneg _)
                  (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
            _ = (2 * η) * ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ‖b u.toNNReal‖ :=
                mul_comm _ _
      _ = (2 * η) * Bnorm := by
          rw [← Finset.mul_sum, ← setIntegral_Icc_eq_sum_dyadic_Ioc hb_t.norm m]
  have h1 : (2 * η) * Bnorm ≤ ε / 2 := by
    dsimp only [η]
    rw [show 2 * (ε / (4 * (Bnorm + 1))) * Bnorm = (2 * ε * Bnorm) / (4 * (Bnorm + 1)) by ring,
      div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

private lemma isCylindricalHSWienerIntegral_finset_range_sum
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    (N : ℕ) {Φk : ℕ → ℝ≥0 → Ω → (U →L[ℝ] H')}
    {Ik : ℕ → ℝ≥0 → Ω → H'}
    (hIk : ∀ k < N, IsCylindricalHSWienerIntegral ℱ P β e T (Φk k) (Ik k)) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ ∑ k ∈ Finset.range N, Φk k s ω)
      (fun t ω ↦ ∑ k ∈ Finset.range N, Ik k t ω) := by
  induction N with
  | zero =>
    have h0 := isCylindricalHSWienerIntegral_zero (H := H') hβ.isCylindricalPreBrownian e T
    convert h0 using 1 <;> ext <;> simp
  | succ N ih =>
    have hprev := ih fun k hk ↦ hIk k (Nat.lt_succ_of_lt hk)
    have hlast := hIk N (Nat.lt_succ_self N)
    simpa only [Finset.sum_range_succ] using hprev.wAdd hβ hlast

private lemma tendsto_l2_clamped_dyadic_inner
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) {Y : ℝ≥0 → Ω → H} (hY : HasContinuousSupMoment ℱ P T 2 Y)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (R : ℕ) {MR : ℝ≥0 → Ω → ℝ}
    (hMR : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ (innerSL ℝ (clampBall (R : ℝ) (Y s ω))).comp (Φ s ω)) MR) :
    Tendsto (fun m : ℕ ↦ ∫ ω,
        ((∑ k ∈ Finset.range (2 ^ m),
            ⟪clampBall (R : ℝ) (Y ((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t) ω),
              I (((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t)) ω -
              I (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t)) ω⟫_ℝ) - MR t ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t
  let ΦR : ℝ≥0 → Ω → (U →L[ℝ] ℝ) :=
    fun r ω ↦ (innerSL ℝ (clampBall (R : ℝ) (Y r ω))).comp (Φ r ω)
  let Ψm (m : ℕ) : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun r ω ↦
    ∑ k ∈ Finset.range (2 ^ m),
      if r ∈ Ioc (s m k) (s m (k + 1)) then
        (innerSL ℝ (clampBall (R : ℝ) (Y (s m k) ω))).comp (Φ r ω)
      else 0
  let Jm (m : ℕ) : ℝ≥0 → Ω → ℝ := fun r ω ↦
    ∑ k ∈ Finset.range (2 ^ m),
      innerSL ℝ (clampBall (R : ℝ) (Y (s m k) ω))
        (I (min (max r (s m k)) (s m (k + 1))) ω - I (s m k) ω)
  have hJm (m : ℕ) : IsCylindricalHSWienerIntegral ℱ P β e T (Ψm m) (Jm m) := by
    refine isCylindricalHSWienerIntegral_finset_range_sum hβ (2 ^ m) fun k hk ↦ ?_
    have hL_meas : StronglyMeasurable[ℱ (s m k)]
        (fun ω ↦ innerSL ℝ (clampBall (R : ℝ) (Y (s m k) ω))) :=
      (InnerProductSpace.toDual ℝ H).continuous.comp_stronglyMeasurable
        ((continuous_clampBall (Nat.cast_nonneg R)).comp_stronglyMeasurable
          (hY.stronglyAdapted ((dyadic_pt_le_end t hk.le).trans ht)))
    have hL_bd (ω : Ω) :
        ‖innerSL ℝ (clampBall (R : ℝ) (Y (s m k) ω))‖ ≤ (R : ℝ) := by
      rw [norm_innerSL_eq_ito]
      exact norm_clampBall_le (Nat.cast_nonneg R) _
    exact hI.indicator_Ioc_comp_left hβ (dyadic_pt_le t (Nat.le_succ k))
      ((dyadic_pt_le_end t (Nat.succ_le_of_lt hk)).trans ht) hL_meas (Nat.cast_nonneg R) hL_bd
  have hJm_eval (m : ℕ) (ω : Ω) : Jm m t ω =
      ∑ k ∈ Finset.range (2 ^ m),
        ⟪clampBall (R : ℝ) (Y (s m k) ω), I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
    have hle1 : s m k ≤ t := dyadic_pt_le_end t hk_lt.le
    have hle2 : s m (k + 1) ≤ t := dyadic_pt_le_end t (Nat.succ_le_of_lt hk_lt)
    rw [max_eq_left hle1, min_eq_right hle2, innerSL_apply_apply]
  have hiso (m : ℕ) :
      ∫ ω, ((∑ k ∈ Finset.range (2 ^ m),
          ⟪clampBall (R : ℝ) (Y (s m k) ω),
            I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ) - MR t ω) ^ 2 ∂P =
      ∫ ω, (∫ r in Icc (0 : ℝ) t,
        (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have hsub := (hJm m).wSub hβ hMR
    have h1 := hsub.integral_norm_sq_eq ht
    simpa only [Real.norm_eq_abs, sq_abs, hJm_eval m] using h1
  have hfun_eq : (fun m : ℕ ↦ ∫ ω,
      ((∑ k ∈ Finset.range (2 ^ m),
          ⟪clampBall (R : ℝ) (Y ((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t) ω),
            I (((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t)) ω -
            I (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t)) ω⟫_ℝ) - MR t ω) ^ 2 ∂P) =
      fun m : ℕ ↦ ∫ ω, (∫ r in Icc (0 : ℝ) t,
        (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
    funext hiso
  rw [hfun_eq]
  have hsub_hs_le (m : ℕ) (ω : Ω) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) t) :
      ∃ k < 2 ^ m, r.toNNReal ∈ Ioc (s m k) (s m (k + 1)) ∧
        (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
          ‖clampBall (R : ℝ) (Y (s m k) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖ ^ 2 *
            (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    have hr0 : (0 : ℝ≥0) < r.toNNReal := Real.toNNReal_pos.mpr hr.1
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    obtain ⟨k, ⟨hk_lt, hk_mem⟩, hk_uniq⟩ := exists_unique_dyadic_Ioc m hr0 hrt
    refine ⟨k, hk_lt, hk_mem, ?_⟩
    have hΨ_eq : Ψm m r.toNNReal ω =
        (innerSL ℝ (clampBall (R : ℝ) (Y (s m k) ω))).comp (Φ r.toNNReal ω) := by
      dsimp only [Ψm]
      rw [Finset.sum_eq_single k]
      · simp only [s, hk_mem, ↓reduceIte]
      · intro k' hk' hne
        have hnot : r.toNNReal ∉ Ioc (s m k') (s m (k' + 1)) := fun hmem ↦
          hne (hk_uniq k' ⟨Finset.mem_range.mp hk', hmem⟩)
        simp only [hnot, ↓reduceIte]
      · intro h; exact (h (Finset.mem_range.mpr hk_lt)).elim
    have hdiff_eq : Ψm m r.toNNReal ω - ΦR r.toNNReal ω =
        (innerSL ℝ (clampBall (R : ℝ) (Y (s m k) ω) -
          clampBall (R : ℝ) (Y r.toNNReal ω))).comp (Φ r.toNNReal ω) := by
      rw [hΨ_eq]; ext u; simp [ΦR]
    rw [hdiff_eq]
    have h1 := hilbertSchmidtNorm_comp_left_le (hI.isHilbertSchmidt (hrt.trans ht) ω)
      (innerSL ℝ (clampBall (R : ℝ) (Y (s m k) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)))
    rw [norm_innerSL_eq_ito] at h1
    simpa only [mul_pow] using
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h1 2
  have hbound_pt (m : ℕ) (ω : Ω) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) t) :
      (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        4 * (R : ℝ) ^ 2 * (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    obtain ⟨k, _, _, hle⟩ := hsub_hs_le m ω hr
    have h2R :
        ‖clampBall (R : ℝ) (Y (s m k) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖ ^ 2 ≤
          4 * (R : ℝ) ^ 2 := by
      have htri :
          ‖clampBall (R : ℝ) (Y (s m k) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖ ≤
            2 * (R : ℝ) := by
        calc ‖clampBall (R : ℝ) (Y (s m k) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖
            ≤ ‖clampBall (R : ℝ) (Y (s m k) ω)‖ +
                ‖clampBall (R : ℝ) (Y r.toNNReal ω)‖ := norm_sub_le _ _
          _ ≤ (R : ℝ) + (R : ℝ) :=
              add_le_add (norm_clampBall_le (Nat.cast_nonneg R) _)
                (norm_clampBall_le (Nat.cast_nonneg R) _)
          _ = 2 * (R : ℝ) := by ring
      calc ‖clampBall (R : ℝ) (Y (s m k) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖ ^ 2
          ≤ (2 * (R : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = 4 * (R : ℝ) ^ 2 := by ring
    exact hle.trans (mul_le_mul_of_nonneg_right h2R (sq_nonneg _))
  have hQ_t_int : Integrable
      (fun ω ↦ ∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have h_ae : ∀ᵐ ω ∂P,
        ‖∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2‖ ≤
          ∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
      filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Icc_subset_Icc_right (by exact_mod_cast ht)))
    have hsm := (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
      (fun r hr ω ↦ hI.isHilbertSchmidt hr ω)).stronglyMeasurable_setIntegral_Icc ht
    exact hI.integrable_integral_hilbertSchmidtNorm_sq.mono'
      ((hsm.mono (ℱ.le t)).aestronglyMeasurable) h_ae
  have hdom_P : Integrable (fun ω ↦
      4 * (R : ℝ) ^ 2 * ∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    hQ_t_int.const_mul _
  have hstep0 : Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_dyadic_step_zero t
  have hlim_omega : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      ∫ r in Icc (0 : ℝ) t, (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2)
      atTop (𝓝 0) := by
    have hall : ∀ᵐ ω ∂P,
        IntegrableOn (fun r : ℝ ↦ (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) T) ∧
        ∀ m : ℕ, IntegrableOn
          (fun r : ℝ ↦ (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) T) :=
      hI.ae_integrableOn_hilbertSchmidtNorm_sq.and
        (ae_all_iff.mpr fun m ↦ ((hJm m).wSub hβ hMR).ae_integrableOn_hilbertSchmidtNorm_sq)
    filter_upwards [hall] with ω ⟨hΦω, hsubω⟩
    have hΦ_Ioc : IntegrableOn (fun r : ℝ ↦ (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Ioc (0 : ℝ) t) :=
      hΦω.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by exact_mod_cast ht)))
    simp_rw [integral_Icc_eq_integral_Ioc]
    suffices h : Tendsto (fun m : ℕ ↦
        ∫ r in Ioc (0 : ℝ) t, (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2)
        atTop (𝓝 (∫ _ in Ioc (0 : ℝ) t, (0 : ℝ))) by
      simpa only [integral_zero] using h
    refine tendsto_integral_of_dominated_convergence
      (fun r : ℝ ↦ 4 * (R : ℝ) ^ 2 * (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun m ↦ (hsubω m).aestronglyMeasurable.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by exact_mod_cast ht))))
      (hΦ_Ioc.const_mul _)
      (fun m ↦ (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hbound_pt m ω hr) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hseq : ∀ m : ℕ, ∃ k < 2 ^ m, r.toNNReal ∈ Ioc (s m k) (s m (k + 1)) ∧
        (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
          ‖clampBall (R : ℝ) (Y (s m k) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖ ^ 2 *
            (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun m ↦ hsub_hs_le m ω hr
    choose km hkm_lt hkm_mem hkm_le using hseq
    have hkm_tendsto : Tendsto (fun m ↦ s m (km m)) atTop (𝓝 r.toNNReal) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hstep0) ε hε
      refine ⟨M, fun m hm ↦ ?_⟩
      have hstep_nn : (0 : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ m := div_nonneg t.val_nonneg (by positivity)
      have hst := hM m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hstep_nn] at hst
      rw [NNReal.dist_eq, Real.coe_toNNReal r hr0.le,
        abs_of_nonpos (sub_nonpos.mpr (by
          simpa only [Real.coe_toNNReal r hr0.le] using NNReal.coe_le_coe.mpr (hkm_mem m).1.le)),
        neg_sub]
      have hle2 : r ≤ (s m (km m + 1) : ℝ) := by
        simpa only [Real.coe_toNNReal r hr0.le] using NNReal.coe_le_coe.mpr (hkm_mem m).2
      exact (sub_le_sub_right hle2 _).trans_lt (by rwa [dyadic_step_sub])
    have hclamp_tendsto : Tendsto (fun m ↦
        ‖clampBall (R : ℝ) (Y (s m (km m)) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖ ^ 2 *
          (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
      have hsub_t : Tendsto (fun m : ℕ ↦
          (⟨s m (km m), (dyadic_pt_le_end t (hkm_lt m).le).trans ht⟩ : Iic T))
          atTop (𝓝 ⟨r.toNNReal, hrt.trans ht⟩) :=
        tendsto_subtype_rng.mpr hkm_tendsto
      have hc0 : ContinuousOn (fun x : ℝ≥0 ↦ clampBall (R : ℝ) (Y x ω)) (Iic T) :=
        (continuous_clampBall (Nat.cast_nonneg R)).comp_continuousOn (hY.continuousOn_path ω)
      have hc_t : Tendsto (fun m ↦ clampBall (R : ℝ) (Y (s m (km m)) ω))
          atTop (𝓝 (clampBall (R : ℝ) (Y r.toNNReal ω))) :=
        (continuousOn_iff_continuous_domRestrict.mp hc0).continuousAt.tendsto.comp hsub_t
      have hn : Tendsto (fun m ↦
          ‖clampBall (R : ℝ) (Y (s m (km m)) ω) - clampBall (R : ℝ) (Y r.toNNReal ω)‖)
          atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hc_t
      simpa only [zero_pow two_ne_zero, zero_mul] using (hn.pow 2).mul_const _
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hkm_le hclamp_tendsto
  suffices h : Tendsto (fun m : ℕ ↦ ∫ ω,
      (∫ r in Icc (0 : ℝ) t,
        (Ψm m r.toNNReal ω - ΦR r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) by
    simpa only [integral_zero] using h
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ 4 * (R : ℝ) ^ 2 *
      ∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
    (fun m ↦ ?_) hdom_P (fun m ↦ ?_) hlim_omega
  · have hsub := (hJm m).wSub hβ hMR
    have hsm := (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hsub.isStronglyProgressiveOn
      (fun r hr ω ↦ hsub.isHilbertSchmidt hr ω)).stronglyMeasurable_setIntegral_Icc ht
    exact (hsm.mono (ℱ.le t)).aestronglyMeasurable
  · filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq,
      ((hJm m).wSub hβ hMR).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω hsubω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    simp_rw [integral_Icc_eq_integral_Ioc]
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (hsubω.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by exact_mod_cast ht))))
      ((hΦω.mono_set (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_right (by exact_mod_cast ht)))).const_mul _)
      measurableSet_Ioc fun r hr ↦ hbound_pt m ω hr

private lemma tendstoInMeasure_of_tendsto_l1 {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hfg_int : ∀ m, Integrable (fun ω ↦ |f m ω - g ω|) P)
    (hlim : Tendsto (fun m ↦ ∫ ω, |f m ω - g ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
    (by simpa only [zero_div] using hlim.div_const ε)
  have h1 : ε * P.real {ω | ε ≤ ‖f m ω - g ω‖} ≤ ∫ ω, |f m ω - g ω| ∂P := by
    simpa only [Real.norm_eq_abs] using
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hfg_int m) ε
  exact (le_div_iff₀' hε).mpr h1

private lemma tendstoInMeasure_dyadic_inner
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) {Y : ℝ≥0 → Ω → H} (hY : HasContinuousSupMoment ℱ P T 2 Y)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsCylindricalInnerIntegral ℱ P β e T Y Φ M) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        ⟪Y ((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t) ω,
          I (((k + 1 : ℕ) / (2 ^ m : ℝ≥0) * t)) ω -
          I (((k : ℝ≥0) / (2 ^ m : ℝ≥0) * t)) ω⟫_ℝ)
      atTop (M t) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t
  let S : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖Y r ω‖) '' Iic T)
  have hS_nn (ω : Ω) : 0 ≤ S ω := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hS_int : Integrable S P :=
    (hY.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
  obtain ⟨Mn, hMn, hlim_M⟩ := hM.exists_approx
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hS_tendsto : Tendsto (fun R : ℕ ↦ (∫ ω, S ω ∂P) / (R : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (∫ ω, S ω ∂P)
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hS_tendsto) (δ / 3) (by positivity)
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hlim_M) ((ε / 2) * (δ / 3)) (by positivity)
  let R : ℕ := max (max R₁ R₂) 1
  have hR_pos : (0 : ℝ) < (R : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hP1 : P.real {ω | (R : ℝ) < S ω} < δ / 3 := by
    have hsub : {ω | (R : ℝ) < S ω} ⊆ {ω | (R : ℝ) ≤ S ω} :=
      fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
    have hmarkov : (R : ℝ) * P.real {ω | (R : ℝ) ≤ S ω} ≤ ∫ ω, S ω ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hS_nn) hS_int (R : ℝ)
    have h1 := hR₁ R ((le_max_left R₁ R₂).trans (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (integral_nonneg hS_nn) hR_pos.le)] at h1
    exact ((measureReal_mono hsub).trans ((le_div_iff₀' hR_pos).mpr hmarkov)).trans_lt h1
  have hP3 : P.real {ω | ε / 2 ≤ |Mn R t ω - M t ω|} < δ / 3 := by
    let D : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ |Mn R r ω - M r ω|) '' Iic T)
    have hD_nn (ω : Ω) : 0 ≤ D ω := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
    have hD_int : Integrable D P := integrable_sSup_abs_sub
      (fun r hr ↦ (hMn R).hasContinuousSupMoment.stronglyAdapted hr)
      (fun ω ↦ (hMn R).hasContinuousSupMoment.continuousOn_path ω)
      (((hMn R).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl)
      (fun r hr ↦ hM.hasContinuousSupMoment.stronglyAdapted hr)
      (fun ω ↦ hM.hasContinuousSupMoment.continuousOn_path ω)
      (hM.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
    have hsub : {ω | ε / 2 ≤ |Mn R t ω - M t ω|} ⊆ {ω | ε / 2 ≤ D ω} := fun ω hω ↦
      hω.trans (abs_le_sSup_image_Iic ht
        (((hMn R).hasContinuousSupMoment.continuousOn_path ω).sub
          (hM.hasContinuousSupMoment.continuousOn_path ω)))
    have hmarkov : (ε / 2) * P.real {ω | ε / 2 ≤ D ω} ≤ ∫ ω, D ω ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hD_nn) hD_int (ε / 2)
    have h2 := hR₂ R ((le_max_right R₁ R₂).trans (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hD_nn)] at h2
    have hdiv : P.real {ω | ε / 2 ≤ D ω} < δ / 3 := by
      have h3 : P.real {ω | ε / 2 ≤ D ω} ≤ (∫ ω, D ω ∂P) / (ε / 2) :=
        (le_div_iff₀' (by positivity)).mpr hmarkov
      exact h3.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
    exact (measureReal_mono hsub).trans_lt hdiv
  let T3R : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    ⟪clampBall (R : ℝ) (Y (s m k) ω), I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ
  have hl2 := tendsto_l2_clamped_dyadic_inner hβ ht hY hI R (hMn R)
  obtain ⟨M₀, hM₀⟩ :=
    (Metric.tendsto_atTop.mp hl2) ((ε / 2) ^ 2 * (δ / 3)) (by positivity)
  refine ⟨M₀, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hP2 : P.real {ω | ε / 2 ≤ |T3R m ω - Mn R t ω|} < δ / 3 := by
    have hT3R_memLp : MemLp (T3R m) 2 P := by
      refine memLp_finsetSum _ fun k hk ↦ ?_
      have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
      have hinc : MemLp (fun ω ↦ I (s m (k + 1)) ω - I (s m k) ω) 2 P :=
        (hI.hasContinuousSupMoment.memLp_eval
          ((dyadic_pt_le_end t (Nat.succ_le_of_lt hk_lt)).trans ht)).sub
          (hI.hasContinuousSupMoment.memLp_eval ((dyadic_pt_le_end t hk_lt.le).trans ht))
      have hcl_sm : StronglyMeasurable (fun ω ↦ clampBall (R : ℝ) (Y (s m k) ω)) :=
        ((continuous_clampBall (Nat.cast_nonneg R)).comp_stronglyMeasurable
          (hY.stronglyAdapted ((dyadic_pt_le_end t hk_lt.le).trans ht))).mono (ℱ.le _)
      refine (hinc.norm.const_mul (R : ℝ)).mono'
        (hcl_sm.aestronglyMeasurable.inner hinc.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |⟪clampBall (R : ℝ) (Y (s m k) ω), I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ|
          ≤ ‖clampBall (R : ℝ) (Y (s m k) ω)‖ * ‖I (s m (k + 1)) ω - I (s m k) ω‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (R : ℝ) * ‖I (s m (k + 1)) ω - I (s m k) ω‖ :=
            mul_le_mul_of_nonneg_right (norm_clampBall_le (Nat.cast_nonneg R) _) (norm_nonneg _)
    have hsq_int : Integrable (fun ω ↦ (T3R m ω - Mn R t ω) ^ 2) P := by
      have hsub := hT3R_memLp.sub ((hMn R).hasContinuousSupMoment.memLp_eval ht)
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hsub.integrable_sq
    have hsub : {ω | ε / 2 ≤ |T3R m ω - Mn R t ω|} ⊆
        {ω | (ε / 2) ^ 2 ≤ (T3R m ω - Mn R t ω) ^ 2} := fun ω hω ↦ by
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ε / 2) hω 2
      exact Set.mem_ofPred_eq.mpr (by simpa only [sq_abs] using hsq)
    have hmarkov : (ε / 2) ^ 2 * P.real {ω | (ε / 2) ^ 2 ≤ (T3R m ω - Mn R t ω) ^ 2} ≤
        ∫ ω, (T3R m ω - Mn R t ω) ^ 2 ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int _
    have hlm := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlm
    have hdiv : P.real {ω | (ε / 2) ^ 2 ≤ (T3R m ω - Mn R t ω) ^ 2} < δ / 3 := by
      have h3 : P.real {ω | (ε / 2) ^ 2 ≤ (T3R m ω - Mn R t ω) ^ 2} ≤
          (∫ ω, (T3R m ω - Mn R t ω) ^ 2 ∂P) / (ε / 2) ^ 2 :=
        (le_div_iff₀' (by positivity)).mpr hmarkov
      exact h3.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
    exact (measureReal_mono hsub).trans_lt hdiv
  have hunion : {ω | ε ≤ ‖(∑ k ∈ Finset.range (2 ^ m),
        ⟪Y (s m k) ω, I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ) - M t ω‖} ⊆
      ({ω | (R : ℝ) < S ω} ∪ {ω | ε / 2 ≤ |T3R m ω - Mn R t ω|}) ∪
        {ω | ε / 2 ≤ |Mn R t ω - M t ω|} := by
    intro ω hω
    by_cases hSR : (R : ℝ) < S ω
    · exact Or.inl (Or.inl hSR)
    · push Not at hSR
      have hT3_eq : (∑ k ∈ Finset.range (2 ^ m),
            ⟪Y (s m k) ω, I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ) = T3R m ω := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle : ‖Y (s m k) ω‖ ≤ (R : ℝ) :=
          (norm_le_sSup_image_Iic ((dyadic_pt_le_end t (Finset.mem_range.mp hk).le).trans ht)
            (hY.continuousOn_path ω)).trans hSR
        simp only [clampBall_def, hle, ↓reduceIte]
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, hT3_eq] at hω
      have htri : |T3R m ω - M t ω| ≤ |T3R m ω - Mn R t ω| + |Mn R t ω - M t ω| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (T3R m ω - Mn R t ω) (Mn R t ω - M t ω)
      by_cases h1 : ε / 2 ≤ |T3R m ω - Mn R t ω|
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (show ε / 2 ≤ |Mn R t ω - M t ω| by linarith)
  calc P.real {ω | ε ≤ ‖(∑ k ∈ Finset.range (2 ^ m),
          ⟪Y (s m k) ω, I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ) - M t ω‖}
      ≤ P.real (({ω | (R : ℝ) < S ω} ∪ {ω | ε / 2 ≤ |T3R m ω - Mn R t ω|}) ∪
          {ω | ε / 2 ≤ |Mn R t ω - M t ω|}) := measureReal_mono hunion
    _ ≤ P.real ({ω | (R : ℝ) < S ω} ∪ {ω | ε / 2 ≤ |T3R m ω - Mn R t ω|}) +
          P.real {ω | ε / 2 ≤ |Mn R t ω - M t ω|} := measureReal_union_le _ _
    _ ≤ (P.real {ω | (R : ℝ) < S ω} + P.real {ω | ε / 2 ≤ |T3R m ω - Mn R t ω|}) +
          P.real {ω | ε / 2 ≤ |Mn R t ω - M t ω|} :=
          add_le_add (measureReal_union_le _ _) le_rfl
    _ < δ := by linarith

omit [CompleteSpace H] in
private lemma norm_sq_sub_eq_ito_decomp (x y ΔB ΔI : H) (hxy : y - x = ΔB + ΔI) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 =
      2 * ⟪ΔB, x⟫_ℝ + ⟪ΔB, (y - x) + ΔI⟫_ℝ + 2 * ⟪x, ΔI⟫_ℝ +
        ‖ΔI‖ ^ 2 := by
  have hy : y = x + (ΔB + ΔI) := by
    have h1 := congrArg (x + ·) hxy
    simpa only [add_sub_cancel] using h1
  rw [hxy, hy, norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm x ΔB]
  ring

private lemma ito_norm_sq_hilbert_fixed
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) {Y b : ℝ≥0 → Ω → H}
    (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T))
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsCylindricalInnerIntegral ℱ P β e T Y Φ M)
    (hrep : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω) + I r ω) :
    ∀ᵐ ω ∂P, ‖Y t ω‖ ^ 2 = ‖Y 0 ω‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) +
      2 * M t ω + ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) / (2 ^ m : ℝ≥0) * t
  let T₁ : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    ⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal ω, Y (s m k) ω⟫_ℝ
  let T₂ : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    ⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal ω,
      (Y (s m (k + 1)) ω - Y (s m k) ω) + (I (s m (k + 1)) ω - I (s m k) ω)⟫_ℝ
  let T₃ : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    ⟪Y (s m k) ω, I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ
  let T₄ : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2
  let Q : Ω → ℝ := fun ω ↦
    ∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hQ_int : Integrable Q P := by
    have h_ae : ∀ᵐ ω ∂P,
        ‖Q ω‖ ≤ ∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
      filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Icc_subset_Icc_right (by exact_mod_cast ht)))
    have hsm := (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
      (fun r hr ω ↦ hI.isHilbertSchmidt hr ω)).stronglyMeasurable_setIntegral_Icc ht
    exact hI.integrable_integral_hilbertSchmidtNorm_sq.mono'
      (hsm.mono (ℱ.le t)).aestronglyMeasurable h_ae
  have hT3_meas : TendstoInMeasure P T₃ atTop (M t) :=
    tendstoInMeasure_dyadic_inner hβ ht hY hI hM
  have hT4_int (m : ℕ) : Integrable (fun ω ↦ |T₄ m ω - Q ω|) P := by
    have hsum : Integrable (T₄ m) P := integrable_finsetSum _ fun k hk ↦ by
      have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
      exact ((hI.hasContinuousSupMoment.memLp_eval
          ((dyadic_pt_le_end t (Nat.succ_le_of_lt hk_lt)).trans ht)).sub
        (hI.hasContinuousSupMoment.memLp_eval
          ((dyadic_pt_le_end t hk_lt.le).trans ht))).norm.integrable_sq
    exact (hsum.sub hQ_int).abs
  have hT4_meas : TendstoInMeasure P T₄ atTop Q :=
    tendstoInMeasure_of_tendsto_l1 hT4_int (hI.tendsto_dyadic_quadVar hβ ht)
  obtain ⟨ns, hns_mono, hT3_ae⟩ := hT3_meas.exists_seq_tendsto_ae
  have hT4_sub : TendstoInMeasure P (fun j ↦ T₄ (ns j)) atTop Q := by
    intro ε hε
    exact (hT4_meas ε hε).comp hns_mono.tendsto_atTop
  obtain ⟨ms, hms_mono, hT4_ae⟩ := hT4_sub.exists_seq_tendsto_ae
  let ks : ℕ → ℕ := ns ∘ ms
  have hks_top : Tendsto ks atTop atTop := hns_mono.tendsto_atTop.comp hms_mono.tendsto_atTop
  filter_upwards [hb_ae, hrep, hT3_ae, hT4_ae] with ω hbω hrepω h3ω h4ω
  have h1ω : Tendsto (fun j ↦ T₁ (ks j) ω) atTop
      (𝓝 (∫ u in Icc (0 : ℝ) t, ⟪b u.toNNReal ω, Y u.toNNReal ω⟫_ℝ)) :=
    (tendsto_dyadic_drift_inner (b := fun r ↦ b r ω) ht hbω
      (hY.continuousOn_path ω)).comp hks_top
  have h2ω : Tendsto (fun j ↦ T₂ (ks j) ω) atTop (𝓝 0) :=
    (tendsto_dyadic_cross_term (b := fun r ↦ b r ω) ht hbω (hY.continuousOn_path ω)
      (hI.hasContinuousSupMoment.continuousOn_path ω)).comp hks_top
  have h3ω' : Tendsto (fun j ↦ T₃ (ks j) ω) atTop (𝓝 (M t ω)) :=
    h3ω.comp hms_mono.tendsto_atTop
  have hident (m : ℕ) :
      ‖Y t ω‖ ^ 2 - ‖Y 0 ω‖ ^ 2 =
        2 * T₁ m ω + T₂ m ω + 2 * T₃ m ω + T₄ m ω := by
    have htele : ‖Y t ω‖ ^ 2 - ‖Y 0 ω‖ ^ 2 =
        ∑ k ∈ Finset.range (2 ^ m),
          (‖Y (s m (k + 1)) ω‖ ^ 2 - ‖Y (s m k) ω‖ ^ 2) := by
      rw [Finset.sum_range_sub (fun k ↦ ‖Y (s m k) ω‖ ^ 2)]
      simp only [s, dyadic_pt_end, Nat.cast_zero, zero_div, zero_mul]
    rw [htele]
    have hstep (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
        ‖Y (s m (k + 1)) ω‖ ^ 2 - ‖Y (s m k) ω‖ ^ 2 =
          2 * ⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal ω,
            Y (s m k) ω⟫_ℝ +
          ⟪∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal ω,
            (Y (s m (k + 1)) ω - Y (s m k) ω) + (I (s m (k + 1)) ω - I (s m k) ω)⟫_ℝ +
          2 * ⟪Y (s m k) ω, I (s m (k + 1)) ω - I (s m k) ω⟫_ℝ +
          ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2 := by
      have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
      have hskT : s m k ≤ T := (dyadic_pt_le_end t hk_lt.le).trans ht
      have hsk1T : s m (k + 1) ≤ T := (dyadic_pt_le_end t (Nat.succ_le_of_lt hk_lt)).trans ht
      have hle_k : (s m k : ℝ) ≤ (s m (k + 1) : ℝ) :=
        NNReal.coe_le_coe.mpr (dyadic_pt_le t (m := m) (Nat.le_succ k))
      have hB_sub : (∫ u in Icc (0 : ℝ) (s m (k + 1) : ℝ), b u.toNNReal ω) -
            (∫ u in Icc (0 : ℝ) (s m k : ℝ), b u.toNNReal ω) =
          ∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal ω := by
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg (s m k)) hle_k,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hbω.mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc_right (by exact_mod_cast hskT))))
            (hbω.mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc (NNReal.coe_nonneg (s m k)) (by exact_mod_cast hsk1T)))),
          add_sub_cancel_left]
      have hΔY : Y (s m (k + 1)) ω - Y (s m k) ω =
          (∫ u in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), b u.toNNReal ω) +
            (I (s m (k + 1)) ω - I (s m k) ω) := by
        rw [hrepω (s m (k + 1)) hsk1T, hrepω (s m k) hskT, ← hB_sub]
        abel
      exact norm_sq_sub_eq_ito_decomp _ _ _ _ hΔY
    rw [Finset.sum_congr rfl hstep]
    dsimp only [T₁, T₂, T₃, T₄]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlim_rhs : Tendsto
      (fun j ↦ 2 * T₁ (ks j) ω + T₂ (ks j) ω + 2 * T₃ (ks j) ω + T₄ (ks j) ω)
      atTop (𝓝 (2 * (∫ u in Icc (0 : ℝ) t, ⟪b u.toNNReal ω, Y u.toNNReal ω⟫_ℝ) + 0 +
        2 * M t ω + Q ω)) :=
    (((h1ω.const_mul 2).add h2ω).add (h3ω'.const_mul 2)).add h4ω
  have hlim_const : Tendsto
      (fun j ↦ 2 * T₁ (ks j) ω + T₂ (ks j) ω + 2 * T₃ (ks j) ω + T₄ (ks j) ω)
      atTop (𝓝 (‖Y t ω‖ ^ 2 - ‖Y 0 ω‖ ^ 2)) := by
    simpa only [← hident] using tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim_const hlim_rhs
  dsimp only [Q] at heq
  linarith

/-- **Pathwise Hilbert-space Itô squared-norm formula** on `[0, T]`: for a continuous
`H`-valued semimartingale `Y_t = Y_0 + ∫_0^t b_s ds + I_t` driven by a cylindrical
Hilbert–Schmidt Wiener integral `I` of `Φ`, with scalar inner stochastic integral
`M_t = ∫_0^t ⟪Y_s, Φ_s dW_s⟫`, we have
`‖Y_t‖^2 = ‖Y_0‖^2 + 2 ∫_0^t ⟪b_s, Y_s⟫ ds + 2 M_t + ∫_0^t ‖Φ_s‖_HS^2 ds`
simultaneously for all `t ≤ T`, almost surely. -/
theorem ito_norm_sq_hilbert
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Y b : ℝ≥0 → Ω → H} (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T))
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsCylindricalInnerIntegral ℱ P β e T Y Φ M)
    (hrep : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω) + I r ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Y t ω‖ ^ 2 = ‖Y 0 ω‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) +
      2 * M t ω + ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Iic T)
  let _ : Countable D := hD_cnt.to_subtype
  have hall_D : ∀ᵐ ω ∂P, ∀ q : D, ‖Y q.val.val ω‖ ^ 2 = ‖Y 0 ω‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) q.val.val, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) +
      2 * M q.val.val ω + ∫ s in Icc (0 : ℝ) q.val.val, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
    ae_all_iff.mpr fun q ↦ ito_norm_sq_hilbert_fixed hβ q.val.property hY hb_ae hI hM hrep
  filter_upwards [hall_D, hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hDω hbω hΦω
  let lhs : Iic T → ℝ := fun q ↦ ‖Y q.val ω‖ ^ 2
  let rhs : Iic T → ℝ := fun q ↦ ‖Y 0 ω‖ ^ 2 +
    2 * (∫ s in Icc (0 : ℝ) q.val, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) +
    2 * M q.val ω + ∫ s in Icc (0 : ℝ) q.val, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hlhs_cont : Continuous lhs :=
    ((continuousOn_iff_continuous_domRestrict.mp (hY.continuousOn_path ω)).norm).pow 2
  have hinner_int :
      IntegrableOn (fun s : ℝ ↦ ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) (Icc (0 : ℝ) T) :=
    integrableOn_inner_of_continuousOn (b := fun r ↦ b r ω) hbω (hY.continuousOn_path ω)
  have hrhs_cont : Continuous rhs := by
    have hc1 : Continuous (fun q : Iic T ↦
        ∫ s in Icc (0 : ℝ) q.val, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_setIntegral_Icc_nnreal hinner_int)
    have hc2 : Continuous (fun q : Iic T ↦ M q.val ω) :=
      continuousOn_iff_continuous_domRestrict.mp (hM.hasContinuousSupMoment.continuousOn_path ω)
    have hc3 : Continuous (fun q : Iic T ↦
        ∫ s in Icc (0 : ℝ) q.val, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_setIntegral_Icc_nnreal hΦω)
    exact ((continuous_const.add (continuous_const.mul hc1)).add (continuous_const.mul hc2)).add hc3
  have heq_fun : lhs = rhs :=
    hlhs_cont.ext_on hD_dense hrhs_cont fun q hq ↦ hDω ⟨q, hq⟩
  intro t ht
  exact congrFun heq_fun ⟨t, ht⟩

private lemma integrable_prod_of_stronglyProgressive {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T t : ℝ≥0} (ht : t ≤ T) {g : ℝ≥0 → Ω → ℝ}
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P) :
    Integrable (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2)
      (P.prod (volume.restrict (Icc (0 : ℝ) t))) := by
  let μt : Measure ℝ := volume.restrict (Icc (0 : ℝ) t)
  let _ : SFinite μt := inferInstance
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast ht)
  have hsm : StronglyMeasurable
      (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2) :=
    hg_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  rw [integrable_prod_iff hsm.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [hg_ae] with ω hω
    refine (hω.mono_set hsub).congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    exact (Set.indicator_of_mem (hsub hs) (fun r : ℝ ↦ g r.toNNReal ω)).symm
  · have hmeas_norm : AEStronglyMeasurable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
          ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) P :=
      hsm.norm.aestronglyMeasurable.integral_prod_right'
    refine hg_int.mono' hmeas_norm ?_
    filter_upwards [hg_ae] with ω hω
    have heq : (∫ s in Icc (0 : ℝ) t,
        ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) =
        ∫ s in Icc (0 : ℝ) t, |g s.toNNReal ω| :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Set.indicator_of_mem (hsub hs), Real.norm_eq_abs]
    rw [heq, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
    exact setIntegral_mono_set hω.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hsub)

private lemma integral_setIntegral_swap_stronglyProgressive {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {T t : ℝ≥0} (ht : t ≤ T) {g : ℝ≥0 → Ω → ℝ}
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P) :
    (∫ ω, (∫ s in Icc (0 : ℝ) t, g s.toNNReal ω) ∂P) =
      ∫ s in Icc (0 : ℝ) t, (∫ ω, g s.toNNReal ω ∂P) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast ht)
  have hprod := integrable_prod_of_stronglyProgressive ht hg_prog hg_ae hg_int
  have hswap := integral_integral_swap (f := fun ω s ↦
    (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) hprod
  have hlhs : (∫ ω, (∫ s in Icc (0 : ℝ) t,
        (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) ∂P) =
      ∫ ω, (∫ s in Icc (0 : ℝ) t, g s.toNNReal ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ Set.indicator_of_mem (hsub hs) _)
  have hrhs : (∫ s in Icc (0 : ℝ) t,
        (∫ ω, (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s ∂P)) =
      ∫ s in Icc (0 : ℝ) t, (∫ ω, g s.toNNReal ω ∂P) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ Set.indicator_of_mem (hsub hs) _)
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- **Expected Hilbert-space Itô squared-norm identity** at every `t ≤ T`. -/
theorem integral_norm_sq_hilbert
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) {Y b : ℝ≥0 → Ω → H} (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hb_prog : IsStronglyProgressiveOn ℱ T b)
    (hb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T))
    (hbY_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ|) P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hrep : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω) + I r ω) :
    ∫ ω, ‖Y t ω‖ ^ 2 ∂P = (∫ ω, ‖Y 0 ω‖ ^ 2 ∂P) +
      2 * (∫ ω, (∫ s in Icc (0 : ℝ) t, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) ∂P) +
      ∫ ω, (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hβ.exists_isCylindricalInnerIntegral e T hY hI.isStronglyProgressiveOn
    (fun _ hr ↦ hI.isHilbertSchmidt hr) hI.ae_integrableOn_hilbertSchmidtNorm_sq
    hI.integrable_integral_hilbertSchmidtNorm_sq
  have hito := ito_norm_sq_hilbert hβ hY hb_ae hI hM hrep
  have hbY_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ⟪b r ω, Y r ω⟫_ℝ) :=
    fun r hr ↦ (hb_prog r hr).inner (hY.isStronglyProgressiveOn r hr)
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast ht)
  have hB_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) t, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ) P := by
    have hsm := (hbY_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)
    refine hbY_int.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hb_ae] with ω hbω
    have hi :=
      integrableOn_inner_of_continuousOn (b := fun r ↦ b r ω) hbω (hY.continuousOn_path ω)
    rw [Real.norm_eq_abs]
    calc |∫ s in Icc (0 : ℝ) t, ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ|
        ≤ ∫ s in Icc (0 : ℝ) t, |⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Icc (0 : ℝ) T, |⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ| :=
          setIntegral_mono_set hi.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall hsub)
  have hQ_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm := ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
      (fun r hr ω ↦ hI.isHilbertSchmidt hr ω)).stronglyMeasurable_setIntegral_Icc ht).mono
      (ℱ.le t)
    refine hI.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_set hΦω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
  have hY0_int : Integrable (fun ω ↦ ‖Y 0 ω‖ ^ 2) P :=
    (hY.memLp_eval zero_le).norm.integrable_sq
  have hM_int : Integrable (fun ω ↦ M t ω) P :=
    (hM.hasContinuousSupMoment.memLp_eval ht).integrable le_rfl
  rw [integral_congr_ae (hito.mono fun ω hω ↦ hω t ht),
    integral_add (((hY0_int.fun_add (hB_int.const_mul 2)).fun_add (hM_int.const_mul 2))) hQ_int,
    integral_add (hY0_int.fun_add (hB_int.const_mul 2)) (hM_int.const_mul 2),
    integral_add hY0_int (hB_int.const_mul 2),
    integral_const_mul, integral_const_mul, hM.integral_eq_zero ht]
  ring

/-- **Constant-rate exponentially weighted expected Hilbert-space Itô identity** on `[0, T]`:
for every `lam : ℝ` and `t ≤ T`,
`e^{-lam t} E[‖Y_t‖^2] - E[‖Y_0‖^2] =
∫_0^t e^{-lam r} E[2 ⟪b_r, Y_r⟫ + ‖Φ_r‖_HS^2 - lam ‖Y_r‖^2] dr`. -/
theorem integral_exp_neg_mul_norm_sq_hilbert
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) (lam : ℝ) {Y b : ℝ≥0 → Ω → H}
    (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hb_prog : IsStronglyProgressiveOn ℱ T b)
    (hb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T))
    (hbY_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ|) P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hrep : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω) + I r ω) :
    Real.exp (-lam * (t : ℝ)) * (∫ ω, ‖Y t ω‖ ^ 2 ∂P) -
      (∫ ω, ‖Y 0 ω‖ ^ 2 ∂P) =
      ∫ r in Icc (0 : ℝ) t, Real.exp (-lam * r) *
        ((∫ ω, (2 * ⟪b r.toNNReal ω, Y r.toNNReal ω⟫_ℝ +
          (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
          lam * (∫ ω, ‖Y r.toNNReal ω‖ ^ 2 ∂P)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let g : ℝ≥0 → Ω → ℝ := fun r ω ↦
    2 * ⟪b r ω, Y r ω⟫_ℝ + (Φ r ω).hilbertSchmidtNorm ^ 2
  have hg_prog : IsStronglyProgressiveOn ℱ T g := fun r hr ↦
    ((hb_prog r hr).inner (hY.isStronglyProgressiveOn r hr)).const_mul 2 |>.add
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) r hr)
  have hg_ae :
      ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T) := by
    filter_upwards [hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hbω hΦω
    exact ((integrableOn_inner_of_continuousOn (b := fun r ↦ b r ω) hbω
      (hY.continuousOn_path ω)).const_mul 2).add hΦω
  have hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P := by
    have hg_abs_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |g r ω|) :=
      fun r hr ↦ continuous_abs.comp_stronglyMeasurable (hg_prog r hr)
    have hsm := (hg_abs_prog.stronglyMeasurable_setIntegral_Icc (le_refl T)).mono (ℱ.le T)
    refine ((hbY_int.const_mul 2).fun_add hI.integrable_integral_hilbertSchmidtNorm_sq).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hbω hΦω
    have hi :=
      integrableOn_inner_of_continuousOn (b := fun r ↦ b r ω) hbω (hY.continuousOn_path ω)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_const_mul, ← integral_add (hi.abs.const_mul 2) hΦω]
    refine setIntegral_mono_on (((hi.const_mul 2).add hΦω).abs)
      ((hi.abs.const_mul 2).add hΦω) measurableSet_Icc fun s _ ↦ ?_
    calc |2 * ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ +
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2|
        ≤ |2 * ⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ| +
            |(Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2| := abs_add_le _ _
      _ = 2 * |⟪b s.toNNReal ω, Y s.toNNReal ω⟫_ℝ| +
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg ((Φ s.toNNReal ω).hilbertSchmidtNorm))]
  have hprod_T := integrable_prod_of_stronglyProgressive (le_refl T) hg_prog hg_ae hg_int
  have hG_int : IntegrableOn (fun s : ℝ ↦ ∫ ω, g s.toNNReal ω ∂P) (Icc (0 : ℝ) T) := by
    have h1 := hprod_T.integral_prod_right
    refine h1.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ Set.indicator_of_mem hs _)
  have hΦ_eq : ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
      (∫ ω, ‖Y s.toNNReal ω‖ ^ 2 ∂P) = (∫ ω, ‖Y (0 : ℝ).toNNReal ω‖ ^ 2 ∂P) +
        ∫ r in (0 : ℝ)..s, (∫ ω, g r.toNNReal ω ∂P) := by
    intro s hs
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hbase := integral_norm_sq_hilbert hβ hsT hY hb_prog hb_ae hbY_int hI hrep
    have hrew : (∫ ω, (∫ r in Icc (0 : ℝ) s.toNNReal, g r.toNNReal ω) ∂P) =
        2 * (∫ ω, (∫ r in Icc (0 : ℝ) s.toNNReal,
          ⟪b r.toNNReal ω, Y r.toNNReal ω⟫_ℝ) ∂P) +
        ∫ ω, (∫ r in Icc (0 : ℝ) s.toNNReal,
          (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
      have hsub : Icc (0 : ℝ) s.toNNReal ⊆ Icc (0 : ℝ) T :=
        Icc_subset_Icc_right (by exact_mod_cast hsT)
      have hbY_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ⟪b r ω, Y r ω⟫_ℝ) :=
        fun r hr ↦ (hb_prog r hr).inner (hY.isStronglyProgressiveOn r hr)
      have hB_i : Integrable (fun ω ↦
          ∫ r in Icc (0 : ℝ) s.toNNReal, ⟪b r.toNNReal ω, Y r.toNNReal ω⟫_ℝ) P := by
        have hsm := (hbY_prog.stronglyMeasurable_setIntegral_Icc hsT).mono (ℱ.le _)
        refine hbY_int.mono' hsm.aestronglyMeasurable ?_
        filter_upwards [hb_ae] with ω hbω
        have hi :=
          integrableOn_inner_of_continuousOn (b := fun r ↦ b r ω) hbω (hY.continuousOn_path ω)
        rw [Real.norm_eq_abs]
        exact (abs_integral_le_integral_abs).trans
          (setIntegral_mono_set hi.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall hsub))
      have hQ_i : Integrable (fun ω ↦
          ∫ r in Icc (0 : ℝ) s.toNNReal, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
        have hsm := ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
          (fun r hr ω ↦ hI.isHilbertSchmidt hr ω)).stronglyMeasurable_setIntegral_Icc
          hsT).mono (ℱ.le _)
        refine hI.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
        filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        exact setIntegral_mono_set hΦω (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub)
      rw [← integral_const_mul, ← integral_add (hB_i.const_mul 2) hQ_i]
      refine integral_congr_ae ?_
      filter_upwards [hb_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hbω hΦω
      have hi := (integrableOn_inner_of_continuousOn (b := fun r ↦ b r ω) hbω
        (hY.continuousOn_path ω)).mono_set hsub
      rw [← integral_const_mul, ← integral_add (hi.const_mul 2) (hΦω.mono_set hsub)]
    have hswap := integral_setIntegral_swap_stronglyProgressive hsT hg_prog hg_ae hg_int
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
      show s = (s.toNNReal : ℝ) from (Real.coe_toNNReal s hs.1).symm,
      Real.toNNReal_coe, ← hswap, hrew, Real.toNNReal_zero]
    linarith
  have hid :=
    exp_neg_mul_sub_eq_integral lam hG_int hΦ_eq ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    ← integral_Icc_eq_integral_Ioc] at hid
  simpa only [sub_zero, Real.toNNReal_coe, Real.toNNReal_zero, g] using hid

end HilbertIto

end ProbabilityTheory

