module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleTree

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Ruelle Tree Laplace Transform and Log-Ratio Iterated Limits

Establishes the uniform power-law decay bound `ruelle_exp_neg_le`, the limiting Laplace
transform `ruelle_laplace_iteratedLim` via Pareto zero-moment convergence, and the Frullani
log-partition difference `ruelle_log_ratio_iteratedLim` (`IteratedLim k` as `B → ∞`).
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Uniform large-`t` Laplace tail decay -/

section LaplaceTailBound

private lemma exp_neg_le_rpow {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    Real.exp (-u) ≤ ((Nat.ceil p + 1 : ℕ) : ℝ) ^ (Nat.ceil p + 1) * u ^ (-p) := by
  set n : ℕ := Nat.ceil p + 1
  have hn1 : 1 ≤ n := by omega
  have hnp_cast : p ≤ (n : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnn_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn1)
  rcases lt_or_ge u 1 with hu1 | hu1
  · have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hup : 1 ≤ u ^ (-p) := by
      have := Real.rpow_le_rpow_of_exponent_ge hu hu1.le (neg_nonpos.mpr hp)
      simpa using this
    exact hexp.trans (by nlinarith)
  · have hadd : 1 + u / (n : ℝ) ≤ Real.exp (u / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (u / (n : ℝ))]
    have hpow : (u / (n : ℝ)) ^ n ≤ Real.exp u := by
      have h1 : u / (n : ℝ) ≤ 1 + u / (n : ℝ) := by linarith
      have hpow1 := pow_le_pow_left₀ (by positivity) (h1.trans hadd) n
      rw [← Real.exp_natCast_mul] at hpow1
      have harg : (n : ℝ) * (u / (n : ℝ)) = u := by field_simp [hn_pos.ne']
      rwa [harg] at hpow1
    have hexp_le : Real.exp (-u) ≤ ((u / (n : ℝ)) ^ n)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (pow_pos (div_pos hu hn_pos) n) hpow
    have hinv : ((u / (n : ℝ)) ^ n)⁻¹ = (n : ℝ) ^ n * u ^ (-(n : ℝ)) := by
      rw [div_pow, inv_div, div_eq_mul_inv, Real.rpow_neg hu.le, Real.rpow_natCast]
    have hup_le : u ^ (-(n : ℝ)) ≤ u ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    exact hexp_le.trans (hinv ▸ mul_le_mul_of_nonneg_left hup_le (by positivity))

private lemma integral_const_ruelle {k : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    ∫ _ : RuelleState k B, c ∂ruelleMeasure k B = c := by
  rw [integral_const, probReal_univ, one_smul]

private lemma integrable_exp_abs_mul_gaussianReal' (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal |c|).add
    (integrable_exp_mul_gaussianReal (-|c|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : c * |z| ≤ |c| * |z| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg z)
  have h2 : Real.exp (|c| * |z|) ≤ Real.exp (|c| * z) + Real.exp (-|c| * z) := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-|c| * z)]
    · rw [abs_of_neg hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|c| * z)]
  exact (Real.exp_le_exp.mpr h1).trans h2

private lemma gaussianReal_Icc_neg_one_one_pos :
    0 < (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) := by
  have hne : gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) ≠ 0 := by
    intro h0
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Icc] at hv
    norm_num at hv
  rw [Measure.real_def]
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

/-- Uniform large-`t` power-law decay of `𝔼[exp (-t * ruelleTreeZ)]` across all branching
vectors `B` with `PosBranching B`, for every exponent `p ≥ 0`. -/
theorem ruelle_exp_neg_le :
    ∀ {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ},
      StrictRuelleWeights m → AdmissibleLeaf G A C →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧
          ∀ (B : Fin k → ℕ), PosBranching B → ∀ (x t : ℝ), 0 < t →
            (∫ ω : RuelleState k B, Real.exp (-t * ruelleTreeZ m a B G x ω)
                ∂ruelleMeasure k B) ≤
              K * Real.exp (M * |x|) * t ^ (-p)
  | 0, _, _, G, A, C, _, hG, p, hp => by
      set C_exp : ℝ := ((Nat.ceil p + 1 : ℕ) : ℝ) ^ (Nat.ceil p + 1)
      refine ⟨C_exp * Real.exp (p * max A 0), p * C,
        mul_nonneg (by positivity) (Real.exp_pos _).le, mul_nonneg hp hG.2.1,
        fun B _ x t ht ↦ ?_⟩
      simp_rw [ruelleTreeZ_zero]
      rw [integral_const, @probReal_univ _ _ (ruelleMeasure 0 B)
        (instIsProbabilityMeasureRuelleMeasure 0 B), one_smul]
      have hG_pos : 0 < G x := admissibleLeaf_pos hG x
      have hexp := exp_neg_le_rpow hp (mul_pos ht hG_pos)
      rw [Real.mul_rpow ht.le hG_pos.le] at hexp
      have hG_low : Real.exp (-A - C * |x|) ≤ G x := (hG.2.2 x).1
      have hG_rpow : G x ^ (-p) ≤ Real.exp (p * max A 0) * Real.exp (p * C * |x|) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hG_low (neg_nonpos.mpr hp)
        rw [← Real.exp_mul] at h1
        have hex : (-A - C * |x|) * (-p) ≤ p * max A 0 + p * C * |x| := by
          have hA : A ≤ max A 0 := le_max_left _ _
          nlinarith
        exact h1.trans ((Real.exp_le_exp.mpr hex).trans_eq (Real.exp_add _ _))
      calc Real.exp (-t * G x)
          = Real.exp (-(t * G x)) := by ring_nf
        _ ≤ C_exp * (t ^ (-p) * G x ^ (-p)) := hexp
        _ ≤ C_exp * (t ^ (-p) * (Real.exp (p * max A 0) * Real.exp (p * C * |x|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_rpow (by positivity))
              (by positivity)
        _ = (C_exp * Real.exp (p * max A 0)) * Real.exp (p * C * |x|) * t ^ (-p) := by ring
  | k + 1, m, a, G, A, C, hm, hG, p, hp => by
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      have hm0 : 0 < m 0 := (hm.1 0).1
      set q : ℝ := max (2 * p) 1
      have hq_nn : 0 ≤ q := le_trans zero_le_one (le_max_right _ _)
      have h2p_le_q : 2 * p ≤ q := le_max_left _ _
      obtain ⟨K_sub, M_sub, hK_nn, hM_nn, hsub⟩ := ruelle_exp_neg_le m' a' hm' hG q hq_nn
      set I₁ : ℝ := ∫ z : ℝ, Real.exp (M_sub * |a 0| * |z|) ∂gaussianReal 0 1
      have hI₁_int :
          Integrable (fun z : ℝ ↦ Real.exp (M_sub * |a 0| * |z|)) (gaussianReal 0 1) :=
        integrable_exp_abs_mul_gaussianReal' _
      have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      set c₀ : ℝ := (1 / 2 : ℝ) * (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1)
      have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) gaussianReal_Icc_neg_one_one_pos
      set r : ℝ := 2 * p / m 0
      have hr_nn : 0 ≤ r := div_nonneg (by positivity) hm0.le
      set C_exp : ℝ := ((Nat.ceil r + 1 : ℕ) : ℝ) ^ (Nat.ceil r + 1)
      set K : ℝ := max 1 (max (K_sub * I₁)
        (max (2 * K_sub * Real.exp (M_sub * |a 0|)) (C_exp * c₀ ^ (-r))))
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨K, M_sub, hK_pos.le, hM_nn, fun B hB x t ht ↦ ?_⟩
      have hLHS_le_one :
          (∫ ω : RuelleState (k + 1) B, Real.exp (-t * ruelleTreeZ m a B G x ω)
              ∂ruelleMeasure (k + 1) B) ≤ 1 := by
        have hint := integrable_ruelle_exp_neg m a B hG.1 (admissibleLeaf_pos hG) hB x ht.le
        refine (integral_mono_ae hint (integrable_const_ruelle B 1) ?_).trans_eq ?_
        · filter_upwards [ae_ruelleTreeZ_pos m a B (admissibleLeaf_pos hG) hB x] with ω hω
          rw [Real.exp_le_one_iff]
          nlinarith
        · exact integral_const_ruelle B 1
      rcases le_or_gt t 1 with ht1 | ht1
      · have htp : 1 ≤ t ^ (-p) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_nonpos.mpr hp)
        have hexp_ge : 1 ≤ Real.exp (M_sub * |x|) :=
          Real.one_le_exp (mul_nonneg hM_nn (abs_nonneg x))
        have h1_le_K : 1 ≤ K := le_max_left _ _
        calc (∫ ω, Real.exp (-t * ruelleTreeZ m a B G x ω) ∂ruelleMeasure (k + 1) B)
            ≤ 1 := hLHS_le_one
          _ ≤ K * Real.exp (M_sub * |x|) * t ^ (-p) := by
              have h12 : 1 ≤ K * Real.exp (M_sub * |x|) :=
                one_le_mul_of_one_le_of_one_le h1_le_K hexp_ge
              exact one_le_mul_of_one_le_of_one_le h12 htp
      · let B' := B ∘ Fin.succ
        have hB' : PosBranching B' := posBranching_succ hB
        have hsucc := ruelle_exp_neg_succ_eq m a B hG.1 (admissibleLeaf_pos hG) hB x ht.le
        let inner : ℝ → ℝ → ℝ := fun u z ↦
          ∫ ω' : RuelleState k B', Real.exp (-t * paretoWeight (m 0) (B 0) u *
            ruelleTreeZ m' a' B' G (x + a 0 * z) ω') ∂ruelleMeasure k B'
        let I_val : ℝ :=
          ∫ u : ℝ, (∫ z : ℝ, inner u z ∂gaussianReal 0 1) ∂unitIntervalMeasure
        have hI_nonneg : 0 ≤ I_val :=
          integral_nonneg fun u ↦ integral_nonneg fun z ↦
            integral_nonneg fun ω' ↦ (Real.exp_pos _).le
        have hf_child :=
          integrable_ruelle_exp_neg_child m a B hG.1 (admissibleLeaf_pos hG) hB x ht.le
        have hf_child' : Integrable
            (fun p : ℝ × ℝ × RuelleState k B' ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
                ruelleTreeZ m' a' B' G (x + a 0 * p.2.1) p.2.2))
            (unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k B'))) :=
          hf_child
        have hu_joint_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            Integrable (fun p : ℝ × RuelleState k B' ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) u *
                ruelleTreeZ m' a' B' G (x + a 0 * p.1) p.2))
              ((gaussianReal 0 1).prod (ruelleMeasure k B')) := by
          intro u hu
          have hsub := measurable_ruelleTreeZ_pair m' a' B' hG.1
          have harg : Measurable (fun p : ℝ × RuelleState k B' ↦ (x + a 0 * p.1, p.2)) :=
            (measurable_const.add (measurable_const.mul measurable_fst)).prodMk measurable_snd
          have hu_meas : Measurable (fun p : ℝ × RuelleState k B' ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) u *
                ruelleTreeZ m' a' B' G (x + a 0 * p.1) p.2)) :=
            Real.measurable_exp.comp (measurable_const.mul (hsub.comp harg))
          refine Integrable.of_bound hu_meas.aestronglyMeasurable 1
            ((Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood B')).mono fun p hp ↦ ?_)
          have hz := ruelleTreeZ_pos_of_good m' a' B' (admissibleLeaf_pos hG) hB'
            (x + a 0 * p.1) hp
          have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [mul_pos hw hz]
        have hI_le_one : I_val ≤ 1 := by
          have hprod : I_val =
              ∫ p : ℝ × ℝ × RuelleState k B',
                Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
                  ruelleTreeZ m' a' B' G (x + a 0 * p.2.1) p.2.2)
                ∂(unitIntervalMeasure.prod
                  ((gaussianReal 0 1).prod (ruelleMeasure k B'))) := by
            rw [integral_prod _ hf_child']
            dsimp only [I_val, inner]
            refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
            exact (integral_prod _ (hu_joint_int u hu)).symm
          rw [hprod]
          refine (integral_mono_ae hf_child' (integrable_const 1) ?_).trans_eq (by simp)
          have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod
              ((gaussianReal 0 1).prod (ruelleMeasure k B'))), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
          have h2 : ∀ᵐ p ∂(unitIntervalMeasure.prod
              ((gaussianReal 0 1).prod (ruelleMeasure k B'))), RuelleGood p.2.2 :=
            Measure.quasiMeasurePreserving_snd.ae
              (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood B'))
          filter_upwards [h1, h2] with q hq1 hq2
          have hw := paretoWeight_pos (α := m 0) (hB 0) hq1.1
          have hz := ruelleTreeZ_pos_of_good m' a' B' (admissibleLeaf_pos hG) hB'
            (x + a 0 * q.2.1) hq2
          rw [Real.exp_le_one_iff]
          nlinarith [mul_pos hw hz]
        have hu_int_fn : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            Integrable (fun z ↦ inner u z) (gaussianReal 0 1) :=
          fun u hu ↦ (hu_joint_int u hu).integral_prod_left
        have hI_int : Integrable (fun u : ℝ ↦ ∫ z : ℝ, inner u z ∂gaussianReal 0 1)
            unitIntervalMeasure := by
          have hmeas : AEStronglyMeasurable
              (fun u : ℝ ↦ ∫ z : ℝ, inner u z ∂gaussianReal 0 1) unitIntervalMeasure := by
            have h1 := hf_child'.integral_prod_left.aestronglyMeasurable
            refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
            dsimp only [inner]
            exact integral_prod _ (hu_joint_int u hu)
          refine Integrable.of_bound hmeas 1
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z ↦
            integral_nonneg fun ω' ↦ (Real.exp_pos _).le)]
          refine (integral_mono_ae (hu_int_fn u hu) (integrable_const 1)
            (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
          have heq : inner u z =
              ∫ ω' : RuelleState k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                ruelleTreeZ m' a' B' G (x + a 0 * z) ω') ∂ruelleMeasure k B' := by
            dsimp only [inner]; ring_nf
          dsimp only
          rw [heq]
          have hint_ω := integrable_ruelle_exp_neg m' a' B' hG.1 (admissibleLeaf_pos hG) hB'
            (x + a 0 * z) (mul_nonneg ht.le (paretoWeight_pos (α := m 0) (hB 0) hu.1).le)
          refine (integral_mono_ae hint_ω (integrable_const_ruelle B' 1) ?_).trans_eq ?_
          · filter_upwards [ae_ruelleTreeZ_pos m' a' B' (admissibleLeaf_pos hG) hB'
              (x + a 0 * z)] with ω' hω'
            rw [Real.exp_le_one_iff]
            have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
            nlinarith [mul_pos hw hω']
          · exact integral_const_ruelle B' 1
        have hBp : (0 : ℝ) < B 0 := Nat.cast_pos.mpr (hB 0)
        rcases le_or_gt (B 0 : ℝ) (t ^ (m 0 / 2)) with hBt | hBt
        · have hI_pow : I_val ^ B 0 ≤ I_val :=
            pow_le_of_le_one hI_nonneg hI_le_one (Nat.ne_of_gt (hB 0))
          have hbound_uz : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℝ,
              inner u z ≤ K_sub * Real.exp (M_sub * |x|) * t ^ (-p) *
                Real.exp (M_sub * |a 0| * |z|) := by
            intro u hu z
            have hw_ge : t ^ (-(1 / 2 : ℝ)) ≤ paretoWeight (m 0) (B 0) u := by
              have hBu : (B 0 : ℝ) * u ≤ t ^ (m 0 / 2) := by nlinarith [hu.2]
              have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hBp hu.1) hBu
                (by rw [neg_div, neg_nonpos]; positivity : -1 / m 0 ≤ 0)
              have hexp : (t ^ (m 0 / 2)) ^ (-1 / m 0) = t ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hm0.ne']
              simpa [paretoWeight_def, hexp] using hrpow
            have htw_ge : t ^ (1 / 2 : ℝ) ≤ t * paretoWeight (m 0) (B 0) u := by
              have hexp : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
                nth_rw 2 [← Real.rpow_one t]
                rw [← Real.rpow_add ht]; congr 1; norm_num
              rw [hexp]
              exact mul_le_mul_of_nonneg_left hw_ge ht.le
            have htw_pos : 0 < t * paretoWeight (m 0) (B 0) u :=
              mul_pos ht (paretoWeight_pos (hB 0) hu.1)
            have hsub_yz := hsub B' hB' (x + a 0 * z) (t * paretoWeight (m 0) (B 0) u) htw_pos
            have hpow_le : (t * paretoWeight (m 0) (B 0) u) ^ (-q) ≤ t ^ (-p) := by
              have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) htw_ge
                (neg_nonpos.mpr hq_nn)
              have h2 : (t ^ (1 / 2 : ℝ)) ^ (-q) = t ^ (-q / 2) := by
                rw [← Real.rpow_mul ht.le]; congr 1; ring
              have h3 : t ^ (-q / 2) ≤ t ^ (-p) :=
                Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
              exact h1.trans (h2 ▸ h3)
            have hexp_tri : Real.exp (M_sub * |x + a 0 * z|) ≤
                Real.exp (M_sub * |x|) * Real.exp (M_sub * |a 0| * |z|) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have htri : |x + a 0 * z| ≤ |x| + |a 0| * |z| :=
                (abs_add_le _ _).trans (by rw [abs_mul])
              have := mul_le_mul_of_nonneg_left htri hM_nn
              linarith
            have heq : inner u z =
                ∫ ω' : RuelleState k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                  ruelleTreeZ m' a' B' G (x + a 0 * z) ω') ∂ruelleMeasure k B' := by
              dsimp only [inner]; ring_nf
            rw [heq]
            calc (∫ ω', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                  ruelleTreeZ m' a' B' G (x + a 0 * z) ω') ∂ruelleMeasure k B')
                ≤ K_sub * Real.exp (M_sub * |x + a 0 * z|) *
                    (t * paretoWeight (m 0) (B 0) u) ^ (-q) := hsub_yz
              _ ≤ K_sub * (Real.exp (M_sub * |x|) * Real.exp (M_sub * |a 0| * |z|)) * t ^ (-p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_tri hK_nn) hpow_le
                    (by positivity) (by positivity)
              _ = K_sub * Real.exp (M_sub * |x|) * t ^ (-p) * Real.exp (M_sub * |a 0| * |z|) := by
                  ring
          have hI_bound : I_val ≤ (K_sub * I₁) * Real.exp (M_sub * |x|) * t ^ (-p) := by
            have hu_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
                ∫ z : ℝ, inner u z ∂gaussianReal 0 1 ≤
                  (K_sub * I₁) * Real.exp (M_sub * |x|) * t ^ (-p) := by
              intro u hu
              have hm := integral_mono (hu_int_fn u hu) (hI₁_int.const_mul _) (hbound_uz u hu)
              rw [integral_const_mul] at hm
              exact hm.trans_eq (by dsimp only [I₁]; ring)
            refine (integral_mono_ae hI_int (integrable_const _)
              (ae_restrict_of_forall_mem measurableSet_Ioo hu_le)).trans_eq ?_
            simp
          have hKI_le : K_sub * I₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
          have hK_mul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKI_le (Real.exp_pos (M_sub * |x|)).le)
            (by positivity : 0 ≤ t ^ (-p))
          exact hsucc.symm ▸ hI_pow.trans (hI_bound.trans hK_mul)
        · rcases le_or_gt (t ^ (q / 2)) (2 * K_sub * Real.exp (M_sub * (|x| + |a 0|))) with
              htq | htq
          · have htp_le : t ^ p ≤ t ^ (q / 2) :=
              Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
            have h1_eq : (1 : ℝ) = t ^ p * t ^ (-p) := by
              rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
            have hK2_le : 2 * K_sub * Real.exp (M_sub * |a 0|) ≤ K :=
              (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            have hrearr : 2 * K_sub * Real.exp (M_sub * (|x| + |a 0|)) =
                (2 * K_sub * Real.exp (M_sub * |a 0|)) * Real.exp (M_sub * |x|) := by
              rw [mul_add, Real.exp_add]; ring
            calc (∫ ω, Real.exp (-t * ruelleTreeZ m a B G x ω) ∂ruelleMeasure (k + 1) B)
                ≤ 1 := hLHS_le_one
              _ = t ^ p * t ^ (-p) := h1_eq
              _ ≤ (t ^ (q / 2)) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right htp_le (by positivity)
              _ ≤ ((2 * K_sub * Real.exp (M_sub * |a 0|)) * Real.exp (M_sub * |x|)) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right (htq.trans_eq hrearr) (by positivity)
              _ ≤ K * Real.exp (M_sub * |x|) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hK2_le (Real.exp_pos _).le) (by positivity)
          · set δ : ℝ := t ^ (m 0 / 2) / (B 0 : ℝ)
            have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos ht _) hBp
            have hδ_lt_one : δ < 1 := (div_lt_one hBp).mpr hBt
            have hinner_half : ∀ u ∈ Set.Ioo (0 : ℝ) δ, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
                inner u z ≤ 1 / 2 := by
              intro u hu z hz
              have hw_ge : t ^ (-(1 / 2 : ℝ)) ≤ paretoWeight (m 0) (B 0) u := by
                have hBu : (B 0 : ℝ) * u < t ^ (m 0 / 2) := by
                  have h1 := hu.2
                  dsimp only [δ] at h1
                  rwa [lt_div_iff₀ hBp, mul_comm] at h1
                have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hBp hu.1) hBu.le
                  (by rw [neg_div, neg_nonpos]; positivity : -1 / m 0 ≤ 0)
                have hexp : (t ^ (m 0 / 2)) ^ (-1 / m 0) = t ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hm0.ne']
                simpa [paretoWeight_def, hexp] using hrpow
              have htw_ge : t ^ (1 / 2 : ℝ) ≤ t * paretoWeight (m 0) (B 0) u := by
                have hexp : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
                  nth_rw 2 [← Real.rpow_one t]
                  rw [← Real.rpow_add ht]; congr 1; norm_num
                rw [hexp]
                exact mul_le_mul_of_nonneg_left hw_ge ht.le
              have htw_pos : 0 < t * paretoWeight (m 0) (B 0) u :=
                mul_pos ht (paretoWeight_pos (hB 0) hu.1)
              have hsub_yz := hsub B' hB' (x + a 0 * z) (t * paretoWeight (m 0) (B 0) u) htw_pos
              have hpow_le : (t * paretoWeight (m 0) (B 0) u) ^ (-q) ≤ t ^ (-(q / 2)) := by
                have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) htw_ge
                  (neg_nonpos.mpr hq_nn)
                have h2 : (t ^ (1 / 2 : ℝ)) ^ (-q) = t ^ (-(q / 2)) := by
                  rw [← Real.rpow_mul ht.le]; congr 1; ring
                exact h1.trans_eq h2
              have hz_abs : |z| ≤ 1 := abs_le.mpr hz
              have hexp_le : Real.exp (M_sub * |x + a 0 * z|) ≤
                  Real.exp (M_sub * (|x| + |a 0|)) := by
                apply Real.exp_le_exp.mpr
                have htri : |x + a 0 * z| ≤ |x| + |a 0| * |z| :=
                  (abs_add_le _ _).trans (by rw [abs_mul])
                have htri' : |x + a 0 * z| ≤ |x| + |a 0| :=
                  htri.trans (by nlinarith [abs_nonneg (a 0)])
                exact mul_le_mul_of_nonneg_left htri' hM_nn
              have heq : inner u z =
                  ∫ ω' : RuelleState k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleTreeZ m' a' B' G (x + a 0 * z) ω') ∂ruelleMeasure k B' := by
                dsimp only [inner]; ring_nf
              rw [heq]
              have hq2_pos : 0 < t ^ (q / 2) := Real.rpow_pos_of_pos ht _
              calc (∫ ω', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleTreeZ m' a' B' G (x + a 0 * z) ω') ∂ruelleMeasure k B')
                  ≤ K_sub * Real.exp (M_sub * |x + a 0 * z|) *
                      (t * paretoWeight (m 0) (B 0) u) ^ (-q) := hsub_yz
                _ ≤ K_sub * Real.exp (M_sub * (|x| + |a 0|)) * t ^ (-(q / 2)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK_nn) hpow_le
                      (by positivity) (by positivity)
                _ = K_sub * Real.exp (M_sub * (|x| + |a 0|)) / t ^ (q / 2) := by
                    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
                _ ≤ 1 / 2 := by
                    rw [div_le_iff₀ hq2_pos]
                    linarith
            have hz_le_one : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℝ, inner u z ≤ 1 := by
              intro u hu z
              have heq : inner u z =
                  ∫ ω' : RuelleState k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleTreeZ m' a' B' G (x + a 0 * z) ω') ∂ruelleMeasure k B' := by
                dsimp only [inner]; ring_nf
              rw [heq]
              have hint_ω := integrable_ruelle_exp_neg m' a' B' hG.1 (admissibleLeaf_pos hG) hB'
                (x + a 0 * z) (mul_nonneg ht.le (paretoWeight_pos (α := m 0) (hB 0) hu.1).le)
              refine (integral_mono_ae hint_ω (integrable_const_ruelle B' 1) ?_).trans_eq ?_
              · filter_upwards [ae_ruelleTreeZ_pos m' a' B' (admissibleLeaf_pos hG) hB'
                  (x + a 0 * z)] with ω' hω'
                rw [Real.exp_le_one_iff]
                have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
                nlinarith [mul_pos hw hω']
              · exact integral_const_ruelle B' 1
            have hu_c0 : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
                ∫ z : ℝ, inner u z ∂gaussianReal 0 1 ≤ 1 - c₀ := by
              intro u hu
              have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hδ_lt_one⟩
              let g_z : ℝ → ℝ :=
                fun z ↦ 1 - (1 / 2 : ℝ) * (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) z
              have hg_int : Integrable g_z (gaussianReal 0 1) :=
                (integrable_const 1).sub
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Icc).const_mul (1 / 2))
              have hmono := integral_mono (hu_int_fn u hu1) hg_int (fun z ↦ by
                dsimp only [g_z]
                by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
                · simp only [Set.indicator_of_mem hz, mul_one]
                  linarith [hinner_half u hu z hz]
                · simp only [Set.indicator_of_notMem hz, mul_zero, sub_zero]
                  exact hz_le_one u hu1 z)
              refine hmono.trans_eq ?_
              dsimp only [g_z]
              rw [integral_sub (integrable_const 1)
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Icc).const_mul _),
                integral_const, probReal_univ, one_smul, integral_const_mul,
                integral_indicator measurableSet_Icc]
              simp [c₀, Measure.real_def]
            have hu_one : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
                ∫ z : ℝ, inner u z ∂gaussianReal 0 1 ≤ 1 := by
              intro u hu
              exact (integral_mono (hu_int_fn u hu) (integrable_const 1)
                (hz_le_one u hu)).trans_eq (by simp)
            have hI_c0 : I_val ≤ 1 - c₀ * δ := by
              let g_u : ℝ → ℝ :=
                fun u ↦ 1 - c₀ * (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ 1) u
              have hg_int : Integrable g_u unitIntervalMeasure :=
                (integrable_const 1).sub
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul c₀)
              have hmono := integral_mono_ae hI_int hg_int
                (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
                  dsimp only [g_u]
                  by_cases hud : u ∈ Set.Ioo (0 : ℝ) δ
                  · simp only [Set.indicator_of_mem hud, mul_one]
                    exact hu_c0 u hud
                  · simp only [Set.indicator_of_notMem hud, mul_zero, sub_zero]
                    exact hu_one u hu)
              refine hmono.trans_eq ?_
              dsimp only [g_u]
              rw [integral_sub (integrable_const 1)
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul _),
                integral_const, probReal_univ, one_smul, integral_const_mul,
                integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def, unitIntervalMeasure_def,
                Measure.restrict_apply measurableSet_Ioo,
                Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hδ_lt_one.le), Real.volume_Ioo,
                sub_zero, ENNReal.toReal_ofReal hδ_pos.le]
            have hI_exp : I_val ≤ Real.exp (-(c₀ * δ)) :=
              hI_c0.trans (by linarith [Real.add_one_le_exp (-(c₀ * δ))])
            have hI_pow : I_val ^ B 0 ≤ Real.exp (-(c₀ * t ^ (m 0 / 2))) := by
              have hpow := pow_le_pow_left₀ hI_nonneg hI_exp (B 0)
              rw [← Real.exp_natCast_mul] at hpow
              refine hpow.trans_eq ?_
              congr 1
              dsimp only [δ]
              field_simp [hBp.ne']
            have hexp_tail := exp_neg_le_rpow hr_nn
              (mul_pos hc₀_pos (Real.rpow_pos_of_pos ht (m 0 / 2)))
            have hexp_t : (c₀ * t ^ (m 0 / 2)) ^ (-r) = c₀ ^ (-r) * t ^ (-p) := by
              rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
              congr 2
              dsimp only [r]
              field_simp [hm0.ne']
            have hexp_x : 1 ≤ Real.exp (M_sub * |x|) :=
              Real.one_le_exp (mul_nonneg hM_nn (abs_nonneg x))
            have hKc_le : C_exp * c₀ ^ (-r) ≤ K :=
              (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            calc (∫ ω, Real.exp (-t * ruelleTreeZ m a B G x ω) ∂ruelleMeasure (k + 1) B)
                = I_val ^ B 0 := hsucc
              _ ≤ Real.exp (-(c₀ * t ^ (m 0 / 2))) := hI_pow
              _ ≤ C_exp * (c₀ * t ^ (m 0 / 2)) ^ (-r) := hexp_tail
              _ = (C_exp * c₀ ^ (-r)) * t ^ (-p) := by rw [hexp_t]; ring
              _ ≤ (C_exp * c₀ ^ (-r)) * Real.exp (M_sub * |x|) * t ^ (-p) := by
                  have h1 : C_exp * c₀ ^ (-r) ≤
                      C_exp * c₀ ^ (-r) * Real.exp (M_sub * |x|) := by
                    have := mul_le_mul_of_nonneg_left hexp_x
                      (by positivity : 0 ≤ C_exp * c₀ ^ (-r))
                    linarith
                  exact mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t ^ (-p))
              _ ≤ K * Real.exp (M_sub * |x|) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hKc_le (Real.exp_pos _).le) (by positivity)

end LaplaceTailBound

/-! ### Limiting Laplace transform along `IteratedLim k` -/

section LaplaceLimit

private lemma paretoWeight_rpow_eq (α γ : ℝ) {B : ℕ} (hB : 1 ≤ B) {u : ℝ} (hu : 0 < u) :
    paretoWeight α B u ^ γ = paretoWeight (α / γ) B u := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  simp only [paretoWeight_def]
  rw [← Real.rpow_mul (mul_pos hBp hu).le]
  congr 1
  rw [div_div_eq_mul_div]
  ring

private lemma topWeight_succ_pos_and_lt {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : StrictRuelleWeights m) :
    0 < m 0 / topWeight k (fun r ↦ m r.succ) ∧
      m 0 / topWeight k (fun r ↦ m r.succ) < 1 := by
  have hm0 : 0 < m 0 := (hm.1 0).1
  have hm_top : m 0 < topWeight k (fun r ↦ m r.succ) := by
    cases k with
    | zero => rw [topWeight_zero]; exact (hm.1 0).2
    | succ k' => exact hm.2 (Fin.succ_pos 0)
  have htop_pos : 0 < topWeight k (fun r ↦ m r.succ) := lt_trans hm0 hm_top
  exact ⟨div_pos hm0 htop_pos, (div_lt_one htop_pos).mpr hm_top⟩

private lemma ruelle_outer_integrable {k : ℕ} (m a : Fin (k + 1) → ℝ) {G : ℝ → ℝ}
    {C A' : ℝ} (hm : StrictRuelleWeights m)
    (hG_φ : AdmissibleLeaf (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x t : ℝ) (ht : 0 < t) (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
    Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1 *
        cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * p.2)) ^
        topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ)))
      (unitIntervalMeasure.prod (gaussianReal 0 1)) := by
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  set γ : ℝ := topWeight k m'
  set τ' : ℝ := ruelleTau k m'
  have hτ'_pos : 0 < τ' := ruelleTau_pos hm'
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1 *
        cascadeExp m' a' G (x + a 0 * p.2)) ^ γ * τ')) := by
    have hw : Measurable (fun p : ℝ × ℝ ↦ paretoWeight (m 0) b₀ p.1) :=
      (measurable_const.mul measurable_fst).pow_const (-1 / m 0)
    have hz : Measurable (fun p : ℝ × ℝ ↦ cascadeExp m' a' G (x + a 0 * p.2)) :=
      hG_φ.1.measurable.comp (measurable_const.add (measurable_const.mul measurable_snd))
    exact Real.measurable_exp.comp
      (((((measurable_const.mul hw).mul hz).pow_const γ).neg).mul measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod (gaussianReal 0 1)),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h1] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hw := paretoWeight_pos (α := m 0) hb₀ hp.1
  have hφ := admissibleLeaf_pos hG_φ (x + a 0 * p.2)
  have hnn : 0 ≤ (t * paretoWeight (m 0) b₀ p.1 *
      cascadeExp m' a' G (x + a 0 * p.2)) ^ γ * τ' :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg ht.le hw.le) hφ.le) _) hτ'_pos.le
  rw [neg_mul]
  linarith

private lemma ruelle_laplace_outer_step {k : ℕ} (m a : Fin (k + 1) → ℝ) {G : ℝ → ℝ}
    {C A' : ℝ} (hm : StrictRuelleWeights m)
    (hG_φ : AdmissibleLeaf (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x t : ℝ) (ht : 0 < t) :
    Tendsto (fun b₀ : ℕ ↦
      (∫ u : ℝ, (∫ z : ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u *
          cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * z)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ))
        ∂gaussianReal 0 1) ∂unitIntervalMeasure) ^ b₀)
      atTop (𝓝 (Real.exp (-(t * cascadeExp m a G x) ^ topWeight (k + 1) m *
        ruelleTau (k + 1) m))) := by
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  have hm0 : 0 < m 0 := (hm.1 0).1
  set γ : ℝ := topWeight k m'
  have hγ_pos : 0 < γ := topWeight_pos hm'
  set τ' : ℝ := ruelleTau k m'
  have hτ'_pos : 0 < τ' := ruelleTau_pos hm'
  set α : ℝ := m 0 / γ
  obtain ⟨hα0, hα1⟩ := topWeight_succ_pos_and_lt hm
  let φ := cascadeExp m' a' G
  let I_fn : ℕ → ℝ := fun b₀ ↦
    ∫ u : ℝ, (∫ z : ℝ,
      Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
      ∂gaussianReal 0 1) ∂unitIntervalMeasure
  let W : ℝ → ℝ := fun z ↦ (t * φ (x + a 0 * z)) ^ γ * τ'
  have hW_pos (z : ℝ) : 0 < W z :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos ht (admissibleLeaf_pos hG_φ (x + a 0 * z))) _) hτ'_pos
  have hW_rpow (z : ℝ) : W z ^ α = t ^ m 0 * τ' ^ α * φ (x + a 0 * z) ^ m 0 := by
    have hφ := admissibleLeaf_pos hG_φ (x + a 0 * z)
    dsimp only [W]
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos ht hφ).le _) hτ'_pos.le,
      ← Real.rpow_mul (mul_pos ht hφ).le, Real.mul_rpow ht.le hφ.le]
    have hγα : γ * α = m 0 := by dsimp only [α]; field_simp [hγ_pos.ne']
    rw [hγα]; ring
  have hW_dom : Integrable (fun z : ℝ ↦ Real.Gamma (1 - α) * W z ^ α) (gaussianReal 0 1) := by
    have hφ_int : Integrable (fun z : ℝ ↦ φ (x + a 0 * z) ^ m 0) (gaussianReal 0 1) := by
      have hc : Continuous (fun z : ℝ ↦ φ (x + a 0 * z) ^ m 0) :=
        (hG_φ.1.comp (continuous_const.add
          (continuous_const.mul continuous_id))).rpow_const
          fun z ↦ Or.inl (admissibleLeaf_pos hG_φ (x + a 0 * z)).ne'
      refine ((integrable_exp_abs_mul_gaussianReal' (m 0 * C * |a 0|)).const_mul
        (Real.exp (m 0 * A' + m 0 * C * |x|))).mono' hc.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hφz := admissibleLeaf_pos hG_φ (x + a 0 * z)
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hφz _)]
      have h1 := Real.rpow_le_rpow hφz.le (hG_φ.2.2 (x + a 0 * z)).2 hm0.le
      rw [← Real.exp_mul] at h1
      have htri : |x + a 0 * z| ≤ |x| + |a 0| * |z| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
      have hex : (A' + C * |x + a 0 * z|) * m 0 ≤
          (m 0 * A' + m 0 * C * |x|) + m 0 * C * |a 0| * |z| := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hG_φ.2.1) hm0.le
        linarith
      exact h1.trans ((Real.exp_le_exp.mpr hex).trans_eq (Real.exp_add _ _))
    have heq : (fun z : ℝ ↦ Real.Gamma (1 - α) * W z ^ α) =
        fun z ↦ (Real.Gamma (1 - α) * t ^ m 0 * τ' ^ α) * φ (x + a 0 * z) ^ m 0 := by
      ext z; rw [hW_rpow]; ring
    rw [heq]
    exact hφ_int.const_mul _
  have hF_int (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :=
    ruelle_outer_integrable m a hm hG_φ x t ht b₀ hb₀
  have h_sub_u (b₀ : ℕ) (hb₀ : 1 ≤ b₀) (z : ℝ) :
      (1 - ∫ u : ℝ, Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
        ∂unitIntervalMeasure) =
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-W z * paretoWeight α b₀ u)) := by
    have hz_meas : Measurable (fun u : ℝ ↦
        Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')) := by
      have hw : Measurable (fun u : ℝ ↦ paretoWeight (m 0) b₀ u) :=
        (measurable_const.mul measurable_id).pow_const (-1 / m 0)
      exact Real.measurable_exp.comp
        (((((measurable_const.mul hw).mul measurable_const).pow_const γ).neg).mul
          measurable_const)
    have hz_int : Integrable (fun u : ℝ ↦
        Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ'))
        unitIntervalMeasure := by
      refine Integrable.of_bound hz_meas.aestronglyMeasurable 1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hw := paretoWeight_pos (α := m 0) hb₀ hu.1
      have hφ := admissibleLeaf_pos hG_φ (x + a 0 * z)
      have hnn : 0 ≤ (t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ' :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg ht.le hw.le) hφ.le) _) hτ'_pos.le
      rw [neg_mul]
      linarith
    have hsub_eq : 1 - ∫ u : ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
        ∂unitIntervalMeasure =
        ∫ u : ℝ, (1 - Real.exp (-(t * paretoWeight (m 0) b₀ u *
          φ (x + a 0 * z)) ^ γ * τ'))
        ∂unitIntervalMeasure := by
      rw [integral_sub (integrable_const (1 : ℝ)) hz_int, integral_const, probReal_univ, one_smul]
    rw [hsub_eq]
    simp only [unitIntervalMeasure_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hw := paretoWeight_pos (α := m 0) hb₀ hu.1
    have hφ := admissibleLeaf_pos hG_φ (x + a 0 * z)
    have hmul_eq : (t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ' =
        W z * paretoWeight α b₀ u := by
      rw [show t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z) =
            (t * φ (x + a 0 * z)) * paretoWeight (m 0) b₀ u by ring,
        Real.mul_rpow (mul_pos ht hφ).le hw.le, paretoWeight_rpow_eq (m 0) γ hb₀ hu.1]
      dsimp only [W, α]; ring
    rw [neg_mul, hmul_eq, ← neg_mul]
  have hF_rew (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
      (b₀ : ℝ) * (1 - I_fn b₀) =
        ∫ z : ℝ, ((b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u))) ∂gaussianReal 0 1 := by
    have hI_eq : I_fn b₀ =
        ∫ z : ℝ, (∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂gaussianReal 0 1 := by
      dsimp only [I_fn]
      rw [← integral_prod _ (hF_int b₀ hb₀), integral_prod_symm _ (hF_int b₀ hb₀)]
    have h1_eq : (1 : ℝ) - I_fn b₀ =
        ∫ z : ℝ, (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂gaussianReal 0 1 := by
      rw [hI_eq, integral_sub (integrable_const (1 : ℝ)) (hF_int b₀ hb₀).integral_prod_right,
        integral_const, probReal_univ, one_smul]
    have hcm : (b₀ : ℝ) * ∫ z : ℝ, (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂gaussianReal 0 1 =
        ∫ z : ℝ, (b₀ : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂gaussianReal 0 1 :=
      (integral_const_mul (b₀ : ℝ) _).symm
    have hfn_eq : (fun z : ℝ ↦ (b₀ : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (x + a 0 * z)) ^ γ * τ')
          ∂unitIntervalMeasure)) =
        fun z : ℝ ↦ (b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u)) :=
      funext fun z ↦ congrArg ((b₀ : ℝ) * ·) (h_sub_u b₀ hb₀ z)
    rw [h1_eq, hcm, hfn_eq]
  let f_z : ℕ → ℝ → ℝ := fun n z ↦
    ((n + 1 : ℕ) : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
      (1 - Real.exp (-W z * paretoWeight α (n + 1) u))
  have hf_z_meas (n : ℕ) : AEStronglyMeasurable (f_z n) (gaussianReal 0 1) := by
    have h1 := (hF_int (n + 1) (by omega)).integral_prod_right
    have heq : f_z n =ᵐ[gaussianReal 0 1] fun z ↦
        ((n + 1 : ℕ) : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) (n + 1) u * φ (x + a 0 * z)) ^ γ * τ')
          ∂unitIntervalMeasure) := by
      refine ae_of_all _ fun z ↦ ?_
      dsimp only [f_z]
      rw [h_sub_u (n + 1) (by omega) z]
    exact (((integrable_const (1 : ℝ)).sub h1).const_mul
      ((n + 1 : ℕ) : ℝ)).aestronglyMeasurable.congr heq.symm
  have hf_z_bound (n : ℕ) :
      ∀ᵐ z ∂gaussianReal 0 1, ‖f_z n z‖ ≤ Real.Gamma (1 - α) * W z ^ α := by
    refine ae_of_all _ fun z ↦ ?_
    have hnn : 0 ≤ f_z n z := by
      refine mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_)
      have hw := paretoWeight_pos (α := α) (by omega : 1 ≤ n + 1) hu.1
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [hW_pos z] :
        -W z * paretoWeight α (n + 1) u ≤ 0)]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact pareto_zero_moment_le hα0 hα1 (by omega : 1 ≤ n + 1) (hW_pos z).le
  have hf_z_lim : ∀ᵐ z ∂gaussianReal 0 1,
      Tendsto (fun n : ℕ ↦ f_z n z) atTop (𝓝 (Real.Gamma (1 - α) * W z ^ α)) := by
    refine ae_of_all _ fun z ↦ ?_
    exact (tendsto_pareto_zero_moment hα0 hα1 (hW_pos z).le).comp (tendsto_add_atTop_nat 1)
  have hdom := tendsto_integral_of_dominated_convergence _ hf_z_meas hW_dom hf_z_bound hf_z_lim
  have hlim_val :
      ∫ z : ℝ, Real.Gamma (1 - α) * W z ^ α ∂gaussianReal 0 1 =
        (t * cascadeExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m := by
    have heq : (fun z : ℝ ↦ Real.Gamma (1 - α) * W z ^ α) =
        fun z ↦ (Real.Gamma (1 - α) * τ' ^ α * t ^ m 0) * φ (x + a 0 * z) ^ m 0 := by
      ext z; rw [hW_rpow]; ring
    rw [heq, integral_const_mul]
    have hcas_nn : 0 ≤ ∫ z : ℝ, φ (x + a 0 * z) ^ m 0 ∂gaussianReal 0 1 :=
      integral_nonneg fun z ↦ Real.rpow_nonneg (admissibleLeaf_pos hG_φ (x + a 0 * z)).le _
    have hcas_eq : cascadeExp m a G x ^ m 0 =
        ∫ z : ℝ, φ (x + a 0 * z) ^ m 0 ∂gaussianReal 0 1 := by
      have hcas_def : cascadeExp m a G x =
          (∫ z : ℝ, φ (x + a 0 * z) ^ m 0 ∂gaussianReal 0 1) ^ (1 / m 0) := rfl
      rw [hcas_def, ← Real.rpow_mul hcas_nn, one_div_mul_cancel hm0.ne', Real.rpow_one]
    have hcas_pos : 0 ≤ cascadeExp m a G x := Real.rpow_nonneg hcas_nn _
    rw [← hcas_eq]
    simp only [topWeight_succ, ruelleTau_succ]
    rw [Real.mul_rpow ht.le hcas_pos]
    dsimp only [α, τ', m']
    ring
  rw [hlim_val] at hdom
  have hten_b : Tendsto (fun b₀ : ℕ ↦ (b₀ : ℝ) * (1 - I_fn b₀)) atTop
      (𝓝 ((t * cascadeExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m)) := by
    rw [Metric.tendsto_atTop] at hdom ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdom ε hε
    refine ⟨N + 1, fun b₀ hb₀ ↦ ?_⟩
    have hbm : N ≤ b₀ - 1 := by omega
    have hfeq : (fun z : ℝ ↦ (b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u))) = f_z (b₀ - 1) :=
      funext fun z ↦ by
        dsimp only [f_z]
        rw [show b₀ - 1 + 1 = b₀ by omega]
    have hdist_eq : dist ((b₀ : ℝ) * (1 - I_fn b₀))
          ((t * cascadeExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m) =
        dist (∫ z : ℝ, f_z (b₀ - 1) z ∂gaussianReal 0 1)
          ((t * cascadeExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m) := by
      rw [hF_rew b₀ (by omega), hfeq]
    rw [hdist_eq]
    exact hN (b₀ - 1) hbm
  have hexp_lim := tendsto_one_sub_div_pow_sub hten_b 0
  rw [← neg_mul] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with b₀ hb₀
  have hb0p : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : 1 - (b₀ : ℝ) * (1 - I_fn b₀) / (b₀ : ℝ) = I_fn b₀ := by
    field_simp [hb0p]; ring
  rw [Nat.sub_zero, hdiv]

private lemma ruelle_laplace_inner_step {k : ℕ} (m a : Fin (k + 1) → ℝ) {G : ℝ → ℝ}
    {A C A' : ℝ} (hm : StrictRuelleWeights m) (hG : AdmissibleLeaf G A C)
    (hG_φ : AdmissibleLeaf (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x t : ℝ) (ht : 0 < t) (b₀ : ℕ) (hb₀ : 1 ≤ b₀)
    (hIH : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℝ,
      IteratedLim k
        (fun bTail ↦ ∫ ω' : RuelleState k bTail,
          Real.exp (-(t * paretoWeight (m 0) b₀ u) *
            ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) bTail G (x + a 0 * z) ω')
          ∂ruelleMeasure k bTail)
        (Real.exp (-(t * paretoWeight (m 0) b₀ u *
          cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * z)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ)))) :
    IteratedLim k
      (fun bTail ↦ ∫ ω : RuelleState (k + 1) (Fin.cons b₀ bTail),
        Real.exp (-t * ruelleTreeZ m a (Fin.cons b₀ bTail) G x ω)
        ∂ruelleMeasure (k + 1) (Fin.cons b₀ bTail))
      ((∫ u : ℝ, (∫ z : ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u *
          cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * z)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ))
        ∂gaussianReal 0 1) ∂unitIntervalMeasure) ^ b₀) := by
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  set γ : ℝ := topWeight k m'
  set τ' : ℝ := ruelleTau k m'
  let φ := cascadeExp m' a' G
  have hw_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < t * paretoWeight (m 0) b₀ u :=
    fun u hu ↦ mul_pos ht (paretoWeight_pos (α := m 0) hb₀ hu.1)
  let f_sub : (Fin k → ℕ) → ℝ × ℝ → ℝ := fun bTail p ↦
    ∫ ω' : RuelleState k bTail,
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1) *
        ruelleTreeZ m' a' bTail G (x + a 0 * p.2) ω') ∂ruelleMeasure k bTail
  let g_lim : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-(t * paretoWeight (m 0) b₀ p.1 * φ (x + a 0 * p.2)) ^ γ * τ')
  have h_assoc_int : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      Integrable (fun q : (ℝ × ℝ) × RuelleState k bTail ↦
        Real.exp (-t * paretoWeight (m 0) b₀ q.1.1 *
          ruelleTreeZ m' a' bTail G (x + a 0 * q.1.2) q.2))
        ((unitIntervalMeasure.prod (gaussianReal 0 1)).prod (ruelleMeasure k bTail)) := by
    intro bTail hbTail
    have hw : Measurable (fun q : (ℝ × ℝ) × RuelleState k bTail ↦
        paretoWeight (m 0) b₀ q.1.1) :=
      (measurable_const.mul (measurable_fst.comp measurable_fst)).pow_const (-1 / m 0)
    have harg : Measurable (fun q : (ℝ × ℝ) × RuelleState k bTail ↦
        (x + a 0 * q.1.2, q.2)) :=
      (measurable_const.add
        (measurable_const.mul (measurable_snd.comp measurable_fst))).prodMk measurable_snd
    have hZ : Measurable (fun q : (ℝ × ℝ) × RuelleState k bTail ↦
        ruelleTreeZ m' a' bTail G (x + a 0 * q.1.2) q.2) :=
      (measurable_ruelleTreeZ_pair m' a' bTail hG.1).comp harg
    have hm_fn : Measurable (fun q : (ℝ × ℝ) × RuelleState k bTail ↦
        Real.exp (-t * paretoWeight (m 0) b₀ q.1.1 *
          ruelleTreeZ m' a' bTail G (x + a 0 * q.1.2) q.2)) :=
      Real.measurable_exp.comp (((measurable_const.mul hw).mul hZ))
    refine Integrable.of_bound hm_fn.aestronglyMeasurable 1 ?_
    have h1 : ∀ᵐ q ∂((unitIntervalMeasure.prod (gaussianReal 0 1)).prod
        (ruelleMeasure k bTail)), q.1.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))
    have h2 : ∀ᵐ q ∂((unitIntervalMeasure.prod (gaussianReal 0 1)).prod
        (ruelleMeasure k bTail)), RuelleGood q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood bTail)
    filter_upwards [h1, h2] with q hq1 hq2
    have hwq := paretoWeight_pos (α := m 0) hb₀ hq1.1
    have hzq := ruelleTreeZ_pos_of_good m' a' bTail (admissibleLeaf_pos hG) hbTail
      (x + a 0 * q.1.2) hq2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hwq hzq]
  have hf_sub_eq : ∀ bTail : Fin k → ℕ, f_sub bTail = fun p : ℝ × ℝ ↦
      ∫ ω' : RuelleState k bTail,
        Real.exp (-t * paretoWeight (m 0) b₀ p.1 *
          ruelleTreeZ m' a' bTail G (x + a 0 * p.2) ω') ∂ruelleMeasure k bTail := by
    intro bTail; ext p; dsimp only [f_sub]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    ring_nf
  have hmeas_bTail : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      AEStronglyMeasurable (f_sub bTail) (unitIntervalMeasure.prod (gaussianReal 0 1)) := by
    intro bTail hbTail
    rw [hf_sub_eq bTail]
    exact (h_assoc_int bTail hbTail).integral_prod_left.aestronglyMeasurable
  have hbound_bTail : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      ∀ᵐ p ∂(unitIntervalMeasure.prod (gaussianReal 0 1)), ‖f_sub bTail p‖ ≤ 1 := by
    intro bTail hbTail
    have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod (gaussianReal 0 1)),
        p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    have hnn : 0 ≤ f_sub bTail p := integral_nonneg fun ω' ↦ (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hint := integrable_ruelle_exp_neg m' a' bTail hG.1 (admissibleLeaf_pos hG) hbTail
      (x + a 0 * p.2) (hw_pos p.1 hp).le
    refine (integral_mono_ae hint (integrable_const_ruelle bTail 1) ?_).trans_eq ?_
    · filter_upwards [ae_ruelleTreeZ_pos m' a' bTail (admissibleLeaf_pos hG) hbTail
        (x + a 0 * p.2)] with ω' hω'
      rw [Real.exp_le_one_iff]
      nlinarith [hw_pos p.1 hp]
    · exact integral_const_ruelle bTail 1
  have hae_lim : ∀ᵐ p ∂(unitIntervalMeasure.prod (gaussianReal 0 1)),
      IteratedLim k (fun bTail ↦ f_sub bTail p) (g_lim p) := by
    have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod (gaussianReal 0 1)),
        p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    exact hIH p.1 hp p.2
  have hiter_prod := iteratedLim_integral_of_dominated hmeas_bTail
    (integrable_const (1 : ℝ)) hbound_bTail hae_lim
  have hiter_pow := iteratedLim_pow b₀ hiter_prod
  have h_lim_eq : ∫ p : ℝ × ℝ, g_lim p ∂(unitIntervalMeasure.prod (gaussianReal 0 1)) =
      ∫ u : ℝ, (∫ z : ℝ, g_lim (u, z) ∂gaussianReal 0 1) ∂unitIntervalMeasure :=
    integral_prod _ (ruelle_outer_integrable m a hm hG_φ x t ht b₀ hb₀)
  rw [h_lim_eq] at hiter_pow
  refine iteratedLim_congr (fun bTail hbTail ↦ ?_) hiter_pow
  have hb_cons : PosBranching (Fin.cons b₀ bTail) := Fin.cases hb₀ hbTail
  have heq_LHS := ruelle_exp_neg_succ_eq m a (Fin.cons b₀ bTail)
    hG.1 (admissibleLeaf_pos hG) hb_cons x ht.le
  have hsucc_eq : Fin.cons b₀ bTail ∘ Fin.succ = bTail := by ext r; simp
  rw [Fin.cons_zero, hsucc_eq] at heq_LHS
  have hprod_eq :
      (∫ p : ℝ × ℝ, f_sub bTail p ∂(unitIntervalMeasure.prod (gaussianReal 0 1))) =
      ∫ u : ℝ, ∫ z : ℝ, ∫ ω' : RuelleState k bTail,
        Real.exp (-t * paretoWeight (m 0) b₀ u *
          ruelleTreeZ m' a' bTail G (x + a 0 * z) ω')
        ∂ruelleMeasure k bTail ∂gaussianReal 0 1 ∂unitIntervalMeasure := by
    rw [hf_sub_eq bTail, integral_prod _ (h_assoc_int bTail hbTail).integral_prod_left]
  rw [← hprod_eq] at heq_LHS
  exact heq_LHS.symm

private lemma ruelle_laplace_iteratedLim_pos :
    ∀ {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ},
      StrictRuelleWeights m → AdmissibleLeaf G A C → ∀ (x t : ℝ), 0 < t →
        IteratedLim k
          (fun B ↦ ∫ ω : RuelleState k B, Real.exp (-t * ruelleTreeZ m a B G x ω)
            ∂ruelleMeasure k B)
          (Real.exp (-(t * cascadeExp m a G x) ^ topWeight k m * ruelleTau k m))
  | 0, _, _, G, _, _, _, _, x, t, _ => by
      simp only [IteratedLim, ruelleMeasure, ruelleTreeZ, cascadeExp, topWeight, ruelleTau,
        Real.rpow_one, mul_one]
      rw [integral_dirac _ (0 : RuelleState 0 _)]
      ring_nf
  | k + 1, m, a, G, A, C, hm, hG, x, t, ht => by
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      obtain ⟨A', hG_φ⟩ := admissibleLeaf_cascadeExp m' a' G
        (fun r ↦ ⟨(hm'.1 r).1, (hm'.1 r).2.le⟩) hG
      refine ⟨_, ruelle_laplace_outer_step m a hm hG_φ x t ht, fun b₀ hb₀ ↦ ?_⟩
      refine ruelle_laplace_inner_step m a hm hG hG_φ x t ht b₀ hb₀ fun u hu z ↦ ?_
      exact ruelle_laplace_iteratedLim_pos m' a' hm' hG (x + a 0 * z)
        (t * paretoWeight (m 0) b₀ u) (mul_pos ht (paretoWeight_pos (α := m 0) hb₀ hu.1))

/-- Limiting Laplace transform of the finite-`B` Ruelle cascade weight along `IteratedLim k`. -/
theorem ruelle_laplace_iteratedLim {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ}
    (hm : StrictRuelleWeights m) (hG : AdmissibleLeaf G A C) (x t : ℝ) (ht : 0 ≤ t) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleState k B, Real.exp (-t * ruelleTreeZ m a B G x ω)
        ∂ruelleMeasure k B)
      (Real.exp (-(t * cascadeExp m a G x) ^ topWeight k m * ruelleTau k m)) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hlim : IteratedLim k (fun _ : Fin k → ℕ ↦ (1 : ℝ))
        (Real.exp (-(0 * cascadeExp m a G x) ^ topWeight k m * ruelleTau k m)) := by
      simpa [Real.zero_rpow (topWeight_pos hm).ne'] using iteratedLim_const k (1 : ℝ)
    exact iteratedLim_congr (fun B _ ↦ by simp) hlim
  · exact ruelle_laplace_iteratedLim_pos m a hm hG x t htpos

end LaplaceLimit

/-! ### Frullani log-ratio limit along `IteratedLim k` -/

section LogRatioLimit

private lemma frullani_scaled_rpow_integral {γ τ L₁ L₂ : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    ∫ s in Set.Ioi (0 : ℝ),
      (Real.exp (-(s * L₂) ^ γ * τ) - Real.exp (-(s * L₁) ^ γ * τ)) / s =
      Real.log L₁ - Real.log L₂ := by
  let φ : ℝ → ℝ := fun s ↦ τ * s ^ γ
  let g : ℝ → ℝ := fun u ↦ (Real.exp (-u * L₂ ^ γ) - Real.exp (-u * L₁ ^ γ)) / u
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact mul_pos hτ (Real.rpow_pos_of_pos hs _)
    · intro hu
      refine ⟨(u / τ) ^ (1 / γ), Real.rpow_pos_of_pos (div_pos hu hτ) _, ?_⟩
      rw [← Real.rpow_mul (div_pos hu hτ).le, one_div_mul_cancel hγ.ne', Real.rpow_one]
      field_simp [hτ.ne']
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    intro s hs t ht hst
    dsimp only [φ] at hst
    have hpow : s ^ γ = t ^ γ := mul_left_cancel₀ hτ.ne' hst
    have hpow' := congr_arg (fun z : ℝ ↦ z ^ (1 / γ)) hpow
    rw [← Real.rpow_mul (le_of_lt hs), ← Real.rpow_mul (le_of_lt ht),
      mul_one_div_cancel hγ.ne', Real.rpow_one, Real.rpow_one] at hpow'
    exact hpow'
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (τ * γ * s ^ (γ - 1)) (Set.Ioi 0) s := by
    intro s hs
    have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs
    have hd := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hs0)).const_mul τ
    exact hd.hasDerivWithinAt.congr_deriv (by ring)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcv
  have hfrul :=
    frullani_integral_exp (Real.rpow_pos_of_pos hL₁ γ) (Real.rpow_pos_of_pos hL₂ γ)
  have hright :
      ∫ s in Set.Ioi (0 : ℝ), |τ * γ * s ^ (γ - 1)| • g (φ s) =
        γ * ∫ s in Set.Ioi (0 : ℝ),
          (Real.exp (-(s * L₂) ^ γ * τ) - Real.exp (-(s * L₁) ^ γ * τ)) / s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hnn : 0 ≤ τ * γ * s ^ (γ - 1) :=
      mul_nonneg (mul_nonneg hτ.le hγ.le) (Real.rpow_nonneg hs0.le _)
    rw [smul_eq_mul, abs_of_nonneg hnn]
    dsimp only [φ, g]
    rw [Real.mul_rpow hs0.le hL₁.le, Real.mul_rpow hs0.le hL₂.le]
    have hpow : s ^ (γ - 1) / s ^ γ = 1 / s := by
      rw [← Real.rpow_sub hs0, show γ - 1 - γ = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
    calc (τ * γ * s ^ (γ - 1)) *
            ((Real.exp (-(τ * s ^ γ) * L₂ ^ γ) - Real.exp (-(τ * s ^ γ) * L₁ ^ γ)) /
              (τ * s ^ γ))
        = γ * (s ^ (γ - 1) / s ^ γ) *
            (Real.exp (-(s ^ γ * L₂ ^ γ) * τ) - Real.exp (-(s ^ γ * L₁ ^ γ) * τ)) := by
          field_simp [hτ.ne']
      _ = γ * ((Real.exp (-(s ^ γ * L₂ ^ γ) * τ) -
            Real.exp (-(s ^ γ * L₁ ^ γ) * τ)) / s) := by
          rw [hpow]; ring
  rw [hfrul, hright] at hcv
  have hlog : Real.log (L₁ ^ γ / L₂ ^ γ) = γ * (Real.log L₁ - Real.log L₂) := by
    have h1 : (L₁ ^ γ) ≠ 0 := (Real.rpow_pos_of_pos hL₁ γ).ne'
    have h2 : (L₂ ^ γ) ≠ 0 := (Real.rpow_pos_of_pos hL₂ γ).ne'
    rw [Real.log_div h1 h2, Real.log_rpow hL₁, Real.log_rpow hL₂]
    ring
  rw [hlog] at hcv
  exact mul_left_cancel₀ hγ.ne' hcv.symm

/-- Iterated limit of the expected log-partition difference `𝔼[log Z(G₁) - log Z(G₂)]` along
`IteratedLim k`: equal to `log (cascadeExp G₁) - log (cascadeExp G₂)` (all `topWeight` and
`ruelleTau` prefactors cancel cleanly). -/
theorem ruelle_log_ratio_iteratedLim {k : ℕ} (m a : Fin k → ℝ)
    {G₁ G₂ : ℝ → ℝ} {A₁ C₁ A₂ C₂ : ℝ} (hm : StrictRuelleWeights m)
    (hG₁ : AdmissibleLeaf G₁ A₁ C₁) (hG₂ : AdmissibleLeaf G₂ A₂ C₂) (x : ℝ) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleState k B,
          (Real.log (ruelleTreeZ m a B G₁ x ω) - Real.log (ruelleTreeZ m a B G₂ x ω))
        ∂ruelleMeasure k B)
      (Real.log (cascadeExp m a G₁ x) - Real.log (cascadeExp m a G₂ x)) := by
  obtain ⟨D₁, hD₁_nn, h₁_small⟩ := ruelle_one_sub_exp_le m a hm hG₁
  obtain ⟨D₂, hD₂_nn, h₂_small⟩ := ruelle_one_sub_exp_le m a hm hG₂
  obtain ⟨K₁, M₁, hK₁_nn, hM₁_nn, h₁_large⟩ :=
    ruelle_exp_neg_le m a hm hG₁ 1 zero_le_one
  obtain ⟨K₂, M₂, hK₂_nn, hM₂_nn, h₂_large⟩ :=
    ruelle_exp_neg_le m a hm hG₂ 1 zero_le_one
  set γ : ℝ := topWeight k m
  have hγ_pos : 0 < γ := topWeight_pos hm
  set τ : ℝ := ruelleTau k m
  have hτ_pos : 0 < τ := ruelleTau_pos hm
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  obtain ⟨A₁', hφ₁⟩ := admissibleLeaf_cascadeExp m a G₁ hm_nn hG₁
  obtain ⟨A₂', hφ₂⟩ := admissibleLeaf_cascadeExp m a G₂ hm_nn hG₂
  set L₁ : ℝ := cascadeExp m a G₁ x
  set L₂ : ℝ := cascadeExp m a G₂ x
  have hL₁_pos : 0 < L₁ := admissibleLeaf_pos hφ₁ x
  have hL₂_pos : 0 < L₂ := admissibleLeaf_pos hφ₂ x
  set c_lo : ℝ := D₁ * Real.exp (C₁ * |x|) + D₂ * Real.exp (C₂ * |x|)
  have hc_lo_nn : 0 ≤ c_lo := add_nonneg (mul_nonneg hD₁_nn (Real.exp_pos _).le)
    (mul_nonneg hD₂_nn (Real.exp_pos _).le)
  set c_hi : ℝ := K₁ * Real.exp (M₁ * |x|) + K₂ * Real.exp (M₂ * |x|)
  have hc_hi_nn : 0 ≤ c_hi := add_nonneg (mul_nonneg hK₁_nn (Real.exp_pos _).le)
    (mul_nonneg hK₂_nn (Real.exp_pos _).le)
  let bound : ℝ → ℝ := fun s ↦
    if s ≤ 1 then c_lo * s ^ (γ - 1) else c_hi * s ^ (-2 : ℝ)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ c_lo * s ^ (γ - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)).1.const_mul _
    have h2 : IntegrableOn (fun s : ℝ ↦ c_hi * s ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro hs; exact (le_or_gt s 1).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ h)
      · rintro (⟨hs, _⟩ | hs)
        · exact hs
        · linarith
    have hint1 : IntegrableOn bound (Set.Ioc 0 1) volume :=
      h1.congr_fun (fun s hs ↦ by dsimp only [bound]; simp [hs.2]) measurableSet_Ioc
    have hint2 : IntegrableOn bound (Set.Ioi 1) volume :=
      h2.congr_fun (fun s hs ↦ by dsimp only [bound]; simp [not_le.mpr hs]) measurableSet_Ioi
    rw [hsplit]
    exact hint1.union hint2
  let μ_s : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F_B : (Fin k → ℕ) → ℝ → ℝ := fun B s ↦
    (∫ ω : RuelleState k B, Real.exp (-s * ruelleTreeZ m a B G₂ x ω) ∂ruelleMeasure k B -
     ∫ ω : RuelleState k B, Real.exp (-s * ruelleTreeZ m a B G₁ x ω) ∂ruelleMeasure k B) / s
  have h_all_B : ∀ B : Fin k → ℕ, (∀ r, 1 ≤ B r) →
      ((∫ ω : RuelleState k B,
          (Real.log (ruelleTreeZ m a B G₁ x ω) - Real.log (ruelleTreeZ m a B G₂ x ω))
        ∂ruelleMeasure k B) = ∫ s in Set.Ioi (0 : ℝ), F_B B s) ∧
      AEStronglyMeasurable (F_B B) μ_s ∧
      ∀ᵐ s ∂μ_s, ‖F_B B s‖ ≤ bound s := by
    intro B hB
    let Z₁ := ruelleTreeZ m a B G₁ x
    let Z₂ := ruelleTreeZ m a B G₂ x
    let H : ℝ × RuelleState k B → ℝ := fun q ↦
      (Real.exp (-q.1 * Z₂ q.2) - Real.exp (-q.1 * Z₁ q.2)) / q.1
    let G_dom : ℝ × RuelleState k B → ℝ := fun q ↦
      if q.1 ≤ 1 then
        (1 - Real.exp (-q.1 * Z₁ q.2)) / q.1 + (1 - Real.exp (-q.1 * Z₂ q.2)) / q.1
      else
        (Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2)) / q.1
    have hZ₁_meas := measurable_ruelleTreeZ m a B hG₁.1 x
    have hZ₂_meas := measurable_ruelleTreeZ m a B hG₂.1 x
    have hH_meas : Measurable H :=
      ((Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd))).sub
        (Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd)))).div
        measurable_fst
    have hG_dom_meas : Measurable G_dom := by
      have hm1 : Measurable (fun q : ℝ × RuelleState k B ↦
          (1 - Real.exp (-q.1 * Z₁ q.2)) / q.1 + (1 - Real.exp (-q.1 * Z₂ q.2)) / q.1) :=
        ((measurable_const.sub (Real.measurable_exp.comp
            (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd)))).div measurable_fst).add
          ((measurable_const.sub (Real.measurable_exp.comp
            (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd)))).div measurable_fst)
      have hm2 : Measurable (fun q : ℝ × RuelleState k B ↦
          (Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2)) / q.1) :=
        ((Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd))).add
          (Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd)))).div
          measurable_fst
      exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hm1 hm2
    have hae_pair : ∀ᵐ q ∂(μ_s.prod (ruelleMeasure k B)),
        q.1 ∈ Set.Ioi (0 : ℝ) ∧ RuelleGood q.2 := by
      have h1 : ∀ᵐ q ∂(μ_s.prod (ruelleMeasure k B)), q.1 ∈ Set.Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      have h2 : ∀ᵐ q ∂(μ_s.prod (ruelleMeasure k B)), RuelleGood q.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood B)
      exact h1.and h2
    have hs_dom_int : ∀ s ∈ Set.Ioi (0 : ℝ),
        Integrable (fun ω : RuelleState k B ↦ G_dom (s, ω)) (ruelleMeasure k B) ∧
          ∫ ω : RuelleState k B, G_dom (s, ω) ∂ruelleMeasure k B ≤ bound s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hi1 := integrable_ruelle_exp_neg m a B hG₁.1 (admissibleLeaf_pos hG₁) hB x hs0.le
      have hi2 := integrable_ruelle_exp_neg m a B hG₂.1 (admissibleLeaf_pos hG₂) hB x hs0.le
      by_cases hs1 : s ≤ 1
      · have hi1' : Integrable (fun ω ↦ 1 - Real.exp (-s * Z₁ ω)) (ruelleMeasure k B) :=
          (integrable_const_ruelle B 1).sub hi1
        have hi2' : Integrable (fun ω ↦ 1 - Real.exp (-s * Z₂ ω)) (ruelleMeasure k B) :=
          (integrable_const_ruelle B 1).sub hi2
        have hint : Integrable (fun ω ↦ G_dom (s, ω)) (ruelleMeasure k B) := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              ((1 - Real.exp (-s * Z₁ ω)) + (1 - Real.exp (-s * Z₂ ω))) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]; ring
          rw [heq]
          exact (hi1'.add hi2').div_const s
        refine ⟨hint, ?_⟩
        have hval : ∫ ω, G_dom (s, ω) ∂ruelleMeasure k B =
            ((∫ ω, (1 - Real.exp (-s * Z₁ ω)) ∂ruelleMeasure k B) +
              (∫ ω, (1 - Real.exp (-s * Z₂ ω)) ∂ruelleMeasure k B)) / s := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              ((1 - Real.exp (-s * Z₁ ω)) + (1 - Real.exp (-s * Z₂ ω))) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]; ring
          rw [heq, integral_div, integral_add hi1' hi2']
        rw [hval]
        dsimp only [bound]
        simp only [hs1, ↓reduceIte]
        have hb1 := h₁_small B hB x hs0.le
        have hb2 := h₂_small B hB x hs0.le
        rw [div_le_iff₀ hs0]
        have hs_eq : s ^ γ = s ^ (γ - 1) * s := by
          calc s ^ γ = s ^ (γ - 1 + 1) := by ring_nf
            _ = s ^ (γ - 1) * s ^ (1 : ℝ) := Real.rpow_add hs0 _ _
            _ = s ^ (γ - 1) * s := by rw [Real.rpow_one]
        calc (∫ ω, 1 - Real.exp (-s * Z₁ ω) ∂ruelleMeasure k B) +
              (∫ ω, 1 - Real.exp (-s * Z₂ ω) ∂ruelleMeasure k B)
            ≤ D₁ * Real.exp (C₁ * |x|) * s ^ γ + D₂ * Real.exp (C₂ * |x|) * s ^ γ := by
              linarith
          _ = c_lo * (s ^ (γ - 1) * s) := by
              rw [hs_eq]; dsimp only [c_lo]; ring
          _ = c_lo * s ^ (γ - 1) * s := by ring
      · have hint : Integrable (fun ω ↦ G_dom (s, ω)) (ruelleMeasure k B) := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              (Real.exp (-s * Z₁ ω) + Real.exp (-s * Z₂ ω)) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]
          rw [heq]
          exact (hi1.add hi2).div_const s
        refine ⟨hint, ?_⟩
        have hval : ∫ ω, G_dom (s, ω) ∂ruelleMeasure k B =
            ((∫ ω, Real.exp (-s * Z₁ ω) ∂ruelleMeasure k B) +
              (∫ ω, Real.exp (-s * Z₂ ω) ∂ruelleMeasure k B)) / s := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              (Real.exp (-s * Z₁ ω) + Real.exp (-s * Z₂ ω)) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]
          rw [heq, integral_div, integral_add hi1 hi2]
        rw [hval]
        dsimp only [bound]
        simp only [hs1, ↓reduceIte]
        have hb1 := h₁_large B hB x s hs0
        have hb2 := h₂_large B hB x s hs0
        rw [div_le_iff₀ hs0]
        have hs_eq : s ^ (-1 : ℝ) = s ^ (-2 : ℝ) * s := by
          calc s ^ (-1 : ℝ) = s ^ ((-2 : ℝ) + 1) := by norm_num
            _ = s ^ (-2 : ℝ) * s ^ (1 : ℝ) := Real.rpow_add hs0 _ _
            _ = s ^ (-2 : ℝ) * s := by rw [Real.rpow_one]
        calc (∫ ω, Real.exp (-s * Z₁ ω) ∂ruelleMeasure k B) +
              (∫ ω, Real.exp (-s * Z₂ ω) ∂ruelleMeasure k B)
            ≤ K₁ * Real.exp (M₁ * |x|) * s ^ (-1 : ℝ) +
                K₂ * Real.exp (M₂ * |x|) * s ^ (-1 : ℝ) := by
              linarith
          _ = c_hi * (s ^ (-2 : ℝ) * s) := by
              rw [hs_eq]; dsimp only [c_hi]; ring
          _ = c_hi * s ^ (-2 : ℝ) * s := by ring
    have hH_int : Integrable H (μ_s.prod (ruelleMeasure k B)) := by
      refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
      have hdom_lint : ∫⁻ q, ‖H q‖ₑ ∂(μ_s.prod (ruelleMeasure k B)) ≤
          ∫⁻ q, ENNReal.ofReal (G_dom q) ∂(μ_s.prod (ruelleMeasure k B)) := by
        refine lintegral_mono_ae (hae_pair.mono fun q hq ↦ ?_)
        have hs0 : 0 < q.1 := hq.1
        have hz1 : 0 < Z₁ q.2 :=
          ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₁) hB x hq.2
        have hz2 : 0 < Z₂ q.2 :=
          ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₂) hB x hq.2
        have he1 : Real.exp (-q.1 * Z₁ q.2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have he2 : Real.exp (-q.1 * Z₂ q.2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hle : ‖H q‖ ≤ G_dom q := by
          rw [Real.norm_eq_abs]
          dsimp only [H, G_dom]
          rw [abs_div, abs_of_pos hs0]
          split_ifs
          · have hsub : Real.exp (-q.1 * Z₂ q.2) - Real.exp (-q.1 * Z₁ q.2) =
                (1 - Real.exp (-q.1 * Z₁ q.2)) - (1 - Real.exp (-q.1 * Z₂ q.2)) := by ring
            rw [hsub]
            have htri := abs_sub (1 - Real.exp (-q.1 * Z₁ q.2)) (1 - Real.exp (-q.1 * Z₂ q.2))
            rw [abs_of_nonneg (sub_nonneg.mpr he1),
              abs_of_nonneg (sub_nonneg.mpr he2)] at htri
            exact (div_le_div_of_nonneg_right htri hs0.le).trans_eq (add_div _ _ _)
          · refine div_le_div_of_nonneg_right ?_ hs0.le
            calc |Real.exp (-q.1 * Z₂ q.2) - Real.exp (-q.1 * Z₁ q.2)|
                ≤ |Real.exp (-q.1 * Z₂ q.2)| + |Real.exp (-q.1 * Z₁ q.2)| := abs_sub _ _
              _ = Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2) := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; ring
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hle)
      have hG_lint :
          ∫⁻ q, ENNReal.ofReal (G_dom q) ∂(μ_s.prod (ruelleMeasure k B)) < ⊤ := by
        have hprod :
            ∫⁻ q : ℝ × RuelleState k B, ENNReal.ofReal (G_dom q)
              ∂(μ_s.prod (ruelleMeasure k B)) =
              ∫⁻ s : ℝ, ∫⁻ ω : RuelleState k B, ENNReal.ofReal (G_dom (s, ω))
                ∂ruelleMeasure k B ∂μ_s :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp hG_dom_meas).aemeasurable
        rw [hprod]
        have h_inner : ∀ s ∈ Set.Ioi (0 : ℝ),
            (∫⁻ ω : RuelleState k B, ENNReal.ofReal (G_dom (s, ω)) ∂ruelleMeasure k B) ≤
              ENNReal.ofReal (bound s) := by
          intro s hs
          have hs0 : 0 < s := hs
          have ⟨hint_s, hle_s⟩ := hs_dom_int s hs
          have hae_nn : ∀ᵐ ω ∂ruelleMeasure k B, 0 ≤ G_dom (s, ω) := by
            filter_upwards [ae_ruelleGood B] with ω hω
            have hz1 := ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₁) hB x hω
            have hz2 := ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₂) hB x hω
            dsimp only [G_dom]
            split_ifs
            · have h1 := Real.exp_le_one_iff.mpr (by nlinarith : -s * Z₁ ω ≤ 0)
              have h2 := Real.exp_le_one_iff.mpr (by nlinarith : -s * Z₂ ω ≤ 0)
              exact add_nonneg (div_nonneg (sub_nonneg.mpr h1) hs0.le)
                (div_nonneg (sub_nonneg.mpr h2) hs0.le)
            · positivity
          rw [← ofReal_integral_eq_lintegral_ofReal hint_s hae_nn]
          exact ENNReal.ofReal_le_ofReal hle_s
        have h_mono : ∫⁻ s in Set.Ioi (0 : ℝ),
            ∫⁻ ω : RuelleState k B, ENNReal.ofReal (G_dom (s, ω)) ∂ruelleMeasure k B ≤
            ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (bound s) :=
          lintegral_mono_ae (μ := volume.restrict (Set.Ioi 0))
            (ae_restrict_of_forall_mem measurableSet_Ioi h_inner)
        have h_fin : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (bound s) < ⊤ := by
          have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ bound s := by
            intro s hs
            have hs0 : 0 < s := hs
            dsimp only [bound]
            split_ifs
            · exact mul_nonneg hc_lo_nn (Real.rpow_nonneg hs0.le _)
            · exact mul_nonneg hc_hi_nn (Real.rpow_nonneg hs0.le _)
          rw [← ofReal_integral_eq_lintegral_ofReal hbound_int
            (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
          exact ENNReal.ofReal_lt_top
        exact h_mono.trans_lt h_fin
      exact hdom_lint.trans_lt hG_lint
    have hlog_eq :
        ∫ ω : RuelleState k B, (Real.log (Z₁ ω) - Real.log (Z₂ ω)) ∂ruelleMeasure k B =
          ∫ ω : RuelleState k B,
            (∫ s in Set.Ioi (0 : ℝ), H (s, ω)) ∂ruelleMeasure k B := by
      refine integral_congr_ae ((ae_ruelleGood B).mono fun ω hω ↦ ?_)
      have hz1 : 0 < Z₁ ω := ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₁) hB x hω
      have hz2 : 0 < Z₂ ω := ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₂) hB x hω
      dsimp only
      rw [← Real.log_div hz1.ne' hz2.ne', ← frullani_integral_exp hz1 hz2]
    have hFubini :
        ∫ ω : RuelleState k B, (∫ s in Set.Ioi (0 : ℝ), H (s, ω)) ∂ruelleMeasure k B =
          ∫ s in Set.Ioi (0 : ℝ),
            (∫ ω : RuelleState k B, H (s, ω) ∂ruelleMeasure k B) := by
      rw [← integral_prod_symm _ hH_int, integral_prod _ hH_int]
    have hcongr_s : ∀ s ∈ Set.Ioi (0 : ℝ),
        (∫ ω : RuelleState k B, H (s, ω) ∂ruelleMeasure k B) = F_B B s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hi1 := integrable_ruelle_exp_neg m a B hG₁.1 (admissibleLeaf_pos hG₁) hB x hs0.le
      have hi2 := integrable_ruelle_exp_neg m a B hG₂.1 (admissibleLeaf_pos hG₂) hB x hs0.le
      dsimp only [H, F_B]
      rw [integral_div, integral_sub hi2 hi1]
    have hlog_eq_s :
        ∫ ω : RuelleState k B, (Real.log (Z₁ ω) - Real.log (Z₂ ω)) ∂ruelleMeasure k B =
          ∫ s in Set.Ioi (0 : ℝ), F_B B s := by
      rw [hlog_eq, hFubini]
      exact setIntegral_congr_fun measurableSet_Ioi hcongr_s
    have hmeas_B : AEStronglyMeasurable (F_B B) μ_s :=
      hH_int.integral_prod_left.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi hcongr_s)
    have hbound_B : ∀ᵐ s ∂μ_s, ‖F_B B s‖ ≤ bound s := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hs
      have ⟨hint_G, hG_le⟩ := hs_dom_int s hs
      have hint_H : Integrable (fun ω : RuelleState k B ↦ H (s, ω)) (ruelleMeasure k B) := by
        have hi1 := integrable_ruelle_exp_neg m a B hG₁.1 (admissibleLeaf_pos hG₁) hB x hs0.le
        have hi2 := integrable_ruelle_exp_neg m a B hG₂.1 (admissibleLeaf_pos hG₂) hB x hs0.le
        dsimp only [H]
        exact (hi2.sub hi1).div_const s
      rw [← hcongr_s s hs]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae hint_H.norm hint_G ?_).trans hG_le)
      filter_upwards [ae_ruelleGood B] with ω hω
      have hz1 := ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₁) hB x hω
      have hz2 := ruelleTreeZ_pos_of_good m a B (admissibleLeaf_pos hG₂) hB x hω
      have he1 : Real.exp (-s * Z₁ ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he2 : Real.exp (-s * Z₂ ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs]
      dsimp only [H, G_dom]
      rw [abs_div, abs_of_pos hs0]
      split_ifs
      · have hsub : Real.exp (-s * Z₂ ω) - Real.exp (-s * Z₁ ω) =
            (1 - Real.exp (-s * Z₁ ω)) - (1 - Real.exp (-s * Z₂ ω)) := by ring
        rw [hsub]
        have htri := abs_sub (1 - Real.exp (-s * Z₁ ω)) (1 - Real.exp (-s * Z₂ ω))
        rw [abs_of_nonneg (sub_nonneg.mpr he1),
          abs_of_nonneg (sub_nonneg.mpr he2)] at htri
        exact (div_le_div_of_nonneg_right htri hs0.le).trans_eq (add_div _ _ _)
      · refine div_le_div_of_nonneg_right ?_ hs0.le
        calc |Real.exp (-s * Z₂ ω) - Real.exp (-s * Z₁ ω)|
            ≤ |Real.exp (-s * Z₂ ω)| + |Real.exp (-s * Z₁ ω)| := abs_sub _ _
          _ = Real.exp (-s * Z₁ ω) + Real.exp (-s * Z₂ ω) := by
              rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; ring
    exact ⟨hlog_eq_s, hmeas_B, hbound_B⟩
  let F_lim : ℝ → ℝ := fun s ↦
    (Real.exp (-(s * L₂) ^ γ * τ) - Real.exp (-(s * L₁) ^ γ * τ)) / s
  have hae_lim : ∀ᵐ s ∂μ_s, IteratedLim k (fun B ↦ F_B B s) (F_lim s) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hlim1 := ruelle_laplace_iteratedLim m a hm hG₁ x s hs0.le
    have hlim2 := ruelle_laplace_iteratedLim m a hm hG₂ x s hs0.le
    have hsub := iteratedLim_sub hlim2 hlim1
    have hmul := iteratedLim_const_mul (s⁻¹) hsub
    have hmul' : IteratedLim k (fun B ↦ s⁻¹ *
        (∫ ω : RuelleState k B, Real.exp (-s * ruelleTreeZ m a B G₂ x ω)
            ∂ruelleMeasure k B -
         ∫ ω : RuelleState k B, Real.exp (-s * ruelleTreeZ m a B G₁ x ω)
            ∂ruelleMeasure k B))
        (F_lim s) := by
      simpa only [F_lim, L₁, L₂, γ, τ, div_eq_mul_inv, mul_comm] using hmul
    exact iteratedLim_congr (fun B _ ↦ by dsimp only [F_B]; ring) hmul'
  have hiter_s := iteratedLim_integral_of_dominated
    (fun B hB ↦ (h_all_B B hB).2.1) hbound_int
    (fun B hB ↦ (h_all_B B hB).2.2) hae_lim
  have hval := frullani_scaled_rpow_integral hγ_pos hτ_pos hL₁_pos hL₂_pos
  have hiter_s' : IteratedLim k (fun b ↦ ∫ s in Set.Ioi (0 : ℝ), F_B b s)
      (Real.log L₁ - Real.log L₂) := by
    simpa only [μ_s, F_lim, hval] using hiter_s
  exact iteratedLim_congr (fun B hB ↦ (h_all_B B hB).1.symm) hiter_s'

end LogRatioLimit

end ProbabilityTheory
