module

public import PaperLib.Dynamics.PlanarCenter.Basic

import PaperLib.Dynamics.PlanarCenter.RotationalNormalForm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Bochner Circle Averaging and Time-Rescaled Rotational Normal Forms

Jointly real-analytic local flows around planar equilibria, Bochner $S^1$-averaging linearization
of $2\pi$-periodic planar centers onto rotation-invariant Euclidean open discs, even power-series
extraction for rotation-invariant real-analytic germs, and assembly of the Poincaré–Lyapunov
rotational normal form from a real-analytic invariant return-time function.

## Main declarations

- **Real-analytic local flow around an equilibrium**:
  `Dynamics.exists_analyticOnNhd_localFlow_zero`: given `Y : ℝ × ℝ → ℝ × ℝ` real-analytic at
  `(0, 0)` with `Y (0, 0) = (0, 0)` and `T_max > 0`, constructs a jointly real-analytic local flow
  `Ψ` on `Ioo (-T_max) T_max ×ˢ Metric.ball (0, 0) δ` via holomorphic Picard iteration in
  Bielecki's exponentially weighted estimate.
- **Bochner $S^1$-averaging linearization of $2\pi$-periodic planar centers**:
  `Dynamics.exists_analyticDiffeomorph_bochner_linearization`: averages a $2\pi$-periodic planar
  flow against clockwise linear rotations over `[0, 2π]` to construct a real-analytic
  `OpenPartialHomeomorph` onto a Euclidean open disc `{w | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2}` conjugating
  `Y` to the linear center `(v.2, -v.1)`.
- **Rotation-invariant real-analytic germ extraction**:
  `Dynamics.exists_analyticAt_sq_sum_of_rotation_invariant`: factors any $SO(2)$-invariant
  real-analytic function on `{w | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2}` as `f (w.1 ^ 2 + w.2 ^ 2)` for a
  univariate real-analytic germ `f` at `0`.
- **Time-rescaled rotational normal form assembly and benchmark witnesses**:
  `Dynamics.exists_rotationalNormalForm_of_analytic_returnTime`,
  `Dynamics.exists_analyticAt_sq_sum_one_add`,
  `Dynamics.not_rotation_invariant_fst_on_euclidean_disc`.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Jointly Real-Analytic Local Flow Around an Equilibrium -/

section LocalAnalyticFlow

private noncomputable def toPi2R : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def fromPi2R : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))

private noncomputable def embPi2C : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM

private noncomputable def rePi2R : (Fin 2 → ℂ) →L[ℝ] (ℝ × ℝ) :=
  (Complex.reCLM.comp (ContinuousLinearMap.proj (0 : Fin 2))).prod
    (Complex.reCLM.comp (ContinuousLinearMap.proj (1 : Fin 2)))

private noncomputable def starPi2CLM : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ Complex.conjCLE.toContinuousLinearMap

private lemma fromPi2R_toPi2R (q : ℝ × ℝ) : fromPi2R (toPi2R q) = q := by
  ext <;> simp [toPi2R, fromPi2R]

private lemma norm_toPi2R (q : ℝ × ℝ) : ‖toPi2R q‖ = ‖q‖ := by
  rw [Prod.norm_def]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
    (max_le (by simpa [toPi2R] using norm_le_pi_norm (toPi2R q) 0)
      (by simpa [toPi2R] using norm_le_pi_norm (toPi2R q) 1))
  fin_cases i <;> simp [toPi2R]

private lemma norm_embPi2C (x : Fin 2 → ℝ) : ‖embPi2C x‖ = ‖x‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
      simpa [embPi2C] using norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (embPi2C x))).mpr fun i ↦ by
      simpa [embPi2C] using norm_le_pi_norm (embPi2C x) i)

private lemma rePi2R_embPi2C_toPi2R (q : ℝ × ℝ) : rePi2R (embPi2C (toPi2R q)) = q := by
  ext <;> simp [rePi2R, embPi2C, toPi2R]

private noncomputable def picardFlowIter (Y_C : (Fin 2 → ℂ) → (Fin 2 → ℂ)) :
    ℕ → ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ)
  | 0 => fun p ↦ p.2
  | n + 1 => fun p ↦
      p.2 + p.1 • ∫ s in (0 : ℝ)..1, Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))

private lemma integral_exp_mul_eq (C A : ℝ) :
    ∫ s in (0 : ℝ)..1, C * A * Real.exp (s * A) = C * (Real.exp A - 1) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ C * Real.exp (u * A)) (C * A * Real.exp (s * A)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * A) A s := by simpa using (hasDerivAt_id' s).mul_const A
    exact ((h1.exp).const_mul C).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ C * A * Real.exp (s * A)) volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp; ring

private lemma picardFlowIter_props {Y_C : (Fin 2 → ℂ) → (Fin 2 → ℂ)} {r_Y R₀ L T_max δ : ℝ}
    (hR₀_lt : R₀ < r_Y) (hL_nn : 0 ≤ L) (hδ : 0 < δ) (hδ_exp : δ * Real.exp (L * T_max) ≤ R₀)
    (hYC_an : AnalyticOnNhd ℂ Y_C (ball 0 r_Y)) (hYC0 : Y_C 0 = 0)
    (hYC_star : ∀ z, Y_C (star z) = star (Y_C z))
    (hYC_norm : ∀ z ∈ closedBall (0 : Fin 2 → ℂ) R₀, ‖Y_C z‖ ≤ L * ‖z‖) (n : ℕ) :
    let D_C : Set (ℂ × (Fin 2 → ℂ)) := closedBall 0 T_max ×ˢ closedBall 0 δ
    let U_C : Set (ℂ × (Fin 2 → ℂ)) := ball 0 T_max ×ˢ ball 0 δ
    ContinuousOn (picardFlowIter Y_C n) D_C ∧
      AnalyticOnNhd ℂ (picardFlowIter Y_C n) U_C ∧
      (∀ p ∈ D_C, ‖picardFlowIter Y_C n p‖ ≤ δ * Real.exp (L * ‖p.1‖)) ∧
      (∀ p ∈ D_C, picardFlowIter Y_C n (star p) = star (picardFlowIter Y_C n p)) ∧
      ∀ τ ∈ closedBall (0 : ℂ) T_max, picardFlowIter Y_C n (τ, 0) = 0 := by
  intro D_C U_C
  have hscale_D : ∀ p ∈ D_C, ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ) * p.1, p.2) ∈ D_C := fun p hp s hs ↦
    ⟨by rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_zero_iff.mp hp.1),
     hp.2⟩
  induction n with
  | zero =>
    refine ⟨continuous_snd.continuousOn, fun _ _ ↦ analyticAt_snd, fun p hp ↦ ?_,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    exact (mem_closedBall_zero_iff.mp hp.2).trans
      (le_mul_of_one_le_right hδ.le (Real.one_le_exp (mul_nonneg hL_nn (norm_nonneg _))))
  | succ n ih =>
    obtain ⟨hcont, han, hnorm, hstar, hzero⟩ := ih
    have hval_R₀ : ∀ p ∈ D_C, ‖picardFlowIter Y_C n p‖ ≤ R₀ := fun p hp ↦
      (hnorm p hp).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.1) hL_nn) hδ.le).trans hδ_exp
    have hF_cont_p : ∀ p ∈ D_C, ContinuousOn
        (fun s : ℝ ↦ Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))) (Icc 0 1) := fun p hp ↦
      (hYC_an.continuousOn.mono (closedBall_subset_ball hR₀_lt)).comp
        (hcont.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk
          continuous_const).continuousOn (hscale_D p hp))
        fun s hs ↦ mem_closedBall_zero_iff.mpr (hval_R₀ _ (hscale_D p hp s hs))
    have hnext_cont : ContinuousOn (picardFlowIter Y_C (n + 1)) D_C := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hclamp : Continuous (fun q : ↥D_C × ℝ ↦
          (((max 0 (min 1 q.2) : ℝ) : ℂ) * q.1.val.1, q.1.val.2)) :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_snd))).mul
          (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))
      have hcmem : ∀ q : ↥D_C × ℝ,
          (((max 0 (min 1 q.2) : ℝ) : ℂ) * q.1.val.1, q.1.val.2) ∈ D_C :=
        fun q ↦ hscale_D q.1.val q.1.property _
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hint_cont : Continuous (fun q : ↥D_C ↦ ∫ s in (0 : ℝ)..1,
          Y_C (picardFlowIter Y_C n (((max 0 (min 1 s) : ℝ) : ℂ) * q.val.1, q.val.2))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (f := fun (q : ↥D_C) (s : ℝ) ↦
            Y_C (picardFlowIter Y_C n (((max 0 (min 1 s) : ℝ) : ℂ) * q.val.1, q.val.2)))
          ((hYC_an.continuousOn.mono (closedBall_subset_ball hR₀_lt)).comp_continuous
            (hcont.comp_continuous hclamp hcmem)
            fun q ↦ mem_closedBall_zero_iff.mpr (hval_R₀ _ (hcmem q))) 0 1
      have hsum_cont : Continuous (fun q : ↥D_C ↦ q.val.2 + q.val.1 • ∫ s in (0 : ℝ)..1,
          Y_C (picardFlowIter Y_C n (((max 0 (min 1 s) : ℝ) : ℂ) * q.val.1, q.val.2))) :=
        (continuous_snd.comp continuous_subtypeVal).add
          ((continuous_fst.comp continuous_subtypeVal).smul hint_cont)
      refine hsum_cont.congr fun q ↦ ?_
      dsimp only [Set.domRestrict, picardFlowIter]; congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hnext_an : AnalyticOnNhd ℂ (picardFlowIter Y_C (n + 1)) U_C := fun p₀ hp₀ ↦ by
      let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
      let φ : ℝ → ℂ := fun s ↦ ((max 0 (min 1 s) : ℝ) : ℂ)
      let f : (ℂ × (Fin 2 → ℂ)) × ℂ → (Fin 2 → ℂ) :=
        fun q ↦ Y_C (picardFlowIter Y_C n (q.2 * q.1.1, q.1.2))
      have hφ_c : Continuous φ :=
        Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
      have hφK : ∀ s : ℝ, φ s ∈ K := fun s ↦
        ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
      have hf_an : ∀ y ∈ K, AnalyticAt ℂ f (p₀, y) := by
        rintro _ ⟨s, hs, rfl⟩
        have hsp_U : ((s : ℂ) * p₀.1, p₀.2) ∈ U_C :=
          ⟨by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
              exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
                (mem_ball_zero_iff.mp hp₀.1),
           hp₀.2⟩
        have hval : picardFlowIter Y_C n ((s : ℂ) * p₀.1, p₀.2) ∈ ball (0 : Fin 2 → ℂ) r_Y :=
          closedBall_subset_ball hR₀_lt (mem_closedBall_zero_iff.mpr (hval_R₀ _
            ⟨ball_subset_closedBall hsp_U.1, ball_subset_closedBall hsp_U.2⟩))
        have harg : AnalyticAt ℂ
            (fun q : (ℂ × (Fin 2 → ℂ)) × ℂ ↦ (q.2 * q.1.1, q.1.2)) (p₀, (s : ℂ)) :=
          (analyticAt_snd.mul (analyticAt_fst.comp analyticAt_fst)).prod
            (analyticAt_snd.comp analyticAt_fst)
        have hu_comp : AnalyticAt ℂ
            (fun q : (ℂ × (Fin 2 → ℂ)) × ℂ ↦ picardFlowIter Y_C n (q.2 * q.1.1, q.1.2))
            (p₀, (s : ℂ)) :=
          (han _ hsp_U).comp_of_eq harg rfl
        exact (hYC_an _ hval).comp_of_eq hu_comp rfl
      have hg_int : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioc 0 1)) :=
        (continuousOn_const.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self
      have hint_an := TauCeti.analyticAt_integral_smul
        (isCompact_Icc.image Complex.continuous_ofReal) hφ_c hφK hf_an hg_int
      refine analyticAt_snd.add
        (analyticAt_fst.smul (hint_an.congr (Eventually.of_forall fun p ↦ ?_)))
      dsimp only
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [f, φ, min_eq_right hs.2, max_eq_right hs.1.le]
    have hnext_norm : ∀ p ∈ D_C, ‖picardFlowIter Y_C (n + 1) p‖ ≤ δ * Real.exp (L * ‖p.1‖) := by
      intro p hp; dsimp only [picardFlowIter]
      have hbd : ∀ s ∈ Ioc (0 : ℝ) 1,
          ‖Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))‖ ≤
            L * δ * Real.exp (s * (L * ‖p.1‖)) := fun s hs ↦ by
        have hs' := Ioc_subset_Icc_self hs
        have hsp := hscale_D p hp s hs'
        have h1 := hYC_norm _ (mem_closedBall_zero_iff.mpr (hval_R₀ _ hsp))
        have h2 := hnorm _ hsp
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1,
          show L * (s * ‖p.1‖) = s * (L * ‖p.1‖) by ring] at h2
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 hL_nn)).trans_eq (by ring)
      have hg_int : IntervalIntegrable
          (fun s : ℝ ↦ L * δ * Real.exp (s * (L * ‖p.1‖))) volume 0 1 :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall hbd) hg_int
      calc ‖p.2 + p.1 • ∫ s in (0 : ℝ)..1, Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))‖
          ≤ δ + ‖p.1‖ * ∫ s in (0 : ℝ)..1, L * δ * Real.exp (s * (L * ‖p.1‖)) :=
            (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp hp.2)
              (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)))
        _ = δ + ∫ s in (0 : ℝ)..1, δ * (L * ‖p.1‖) * Real.exp (s * (L * ‖p.1‖)) := by
            rw [← intervalIntegral.integral_const_mul]
            exact congrArg (δ + ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
        _ = δ * Real.exp (L * ‖p.1‖) := by rw [integral_exp_mul_eq]; ring
    have hnext_star : ∀ p ∈ D_C,
        picardFlowIter Y_C (n + 1) (star p) = star (picardFlowIter Y_C (n + 1) p) := by
      intro p hp; dsimp only [picardFlowIter]
      have hstar_eq : ∀ v : Fin 2 → ℂ, starPi2CLM v = star v := fun v ↦ by
        ext i; simp [starPi2CLM]
      have hint_star : (∫ s in (0 : ℝ)..1,
          star (Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2)))) =
          star (∫ s in (0 : ℝ)..1, Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))) := by
        simpa only [hstar_eq] using
          (starPi2CLM.intervalIntegral_comp_comm
            ((hF_cont_p p hp).intervalIntegrable_of_Icc zero_le_one))
      have hcongr : (∫ s in (0 : ℝ)..1,
          Y_C (picardFlowIter Y_C n ((s : ℂ) * (star p).1, (star p).2))) =
          ∫ s in (0 : ℝ)..1, star (Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          rw [show ((s : ℂ) * (star p).1, (star p).2) = star ((s : ℂ) * p.1, p.2) by ext <;> simp,
            hstar _ (hscale_D p hp s hs), hYC_star]
      rw [hcongr, hint_star]; ext i; simp
    have hnext_zero : ∀ τ ∈ closedBall (0 : ℂ) T_max, picardFlowIter Y_C (n + 1) (τ, 0) = 0 := by
      intro τ hτ; dsimp only [picardFlowIter]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : Fin 2 → ℂ)) fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        rw [hzero _ (hscale_D (τ, 0) ⟨hτ, mem_closedBall_self hδ.le⟩ s hs).1, hYC0]]
      simp
    exact ⟨hnext_cont, hnext_an, hnext_norm, hnext_star, hnext_zero⟩

private lemma picardFlowIter_bielecki_diff {Y_C : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    {r_Y R₀ L T_max δ : ℝ}
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < r_Y) (hL_nn : 0 ≤ L) (hδ : 0 < δ)
    (hδ_exp : δ * Real.exp (L * T_max) ≤ R₀)
    (hYC_an : AnalyticOnNhd ℂ Y_C (ball 0 r_Y)) (hYC0 : Y_C 0 = 0)
    (hYC_star : ∀ z, Y_C (star z) = star (Y_C z))
    (hYC_norm : ∀ z ∈ closedBall (0 : Fin 2 → ℂ) R₀, ‖Y_C z‖ ≤ L * ‖z‖)
    (hYC_lip : LipschitzOnWith L.toNNReal Y_C (closedBall 0 R₀)) (n : ℕ) :
    ∀ p ∈ (closedBall (0 : ℂ) T_max ×ˢ closedBall (0 : Fin 2 → ℂ) δ),
      ‖picardFlowIter Y_C (n + 1) p - picardFlowIter Y_C n p‖ ≤
        (2 * R₀) * (1 / 2 : ℝ) ^ n * Real.exp ((2 * L + 1) * ‖p.1‖) := by
  set D_C : Set (ℂ × (Fin 2 → ℂ)) := closedBall 0 T_max ×ˢ closedBall 0 δ
  set K : ℝ := 2 * L + 1
  have hval_R₀ : ∀ m, ∀ p ∈ D_C, ‖picardFlowIter Y_C m p‖ ≤ R₀ := fun m p hp ↦
    ((picardFlowIter_props hR₀_lt hL_nn hδ hδ_exp hYC_an hYC0 hYC_star hYC_norm m).2.2.1 p
      hp).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.1) hL_nn) hδ.le).trans hδ_exp
  have hscale_D : ∀ p ∈ D_C, ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ) * p.1, p.2) ∈ D_C := fun p hp s hs ↦
    ⟨by rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_zero_iff.mp hp.1),
     hp.2⟩
  induction n with
  | zero =>
    intro p hp
    calc ‖picardFlowIter Y_C 1 p - picardFlowIter Y_C 0 p‖
        ≤ R₀ + R₀ := (norm_sub_le _ _).trans (add_le_add (hval_R₀ 1 p hp) (hval_R₀ 0 p hp))
      _ ≤ (2 * R₀) * (1 / 2 : ℝ) ^ 0 * Real.exp (K * ‖p.1‖) := by
          have h1 : (1 : ℝ) ≤ Real.exp (K * ‖p.1‖) :=
            Real.one_le_exp (mul_nonneg (by dsimp [K]; linarith) (norm_nonneg _))
          nlinarith [hR₀_pos]
  | succ n ih =>
    intro p hp
    have hint_m : ∀ m, IntervalIntegrable
        (fun s : ℝ ↦ Y_C (picardFlowIter Y_C m ((s : ℂ) * p.1, p.2))) volume 0 1 := fun m ↦
      ((hYC_an.continuousOn.mono (closedBall_subset_ball hR₀_lt)).comp
        ((picardFlowIter_props hR₀_lt hL_nn hδ hδ_exp hYC_an hYC0 hYC_star hYC_norm m).1.comp
          ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn
          (hscale_D p hp))
        fun s hs ↦ mem_closedBall_zero_iff.mpr (hval_R₀ m _ (hscale_D p hp s hs))
        ).intervalIntegrable_of_Icc zero_le_one
    have hdiff_eq : picardFlowIter Y_C (n + 2) p - picardFlowIter Y_C (n + 1) p =
        p.1 • ∫ s in (0 : ℝ)..1, (Y_C (picardFlowIter Y_C (n + 1) ((s : ℂ) * p.1, p.2)) -
          Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))) := by
      change (p.2 + p.1 • ∫ s in (0 : ℝ)..1,
          Y_C (picardFlowIter Y_C (n + 1) ((s : ℂ) * p.1, p.2))) -
        (p.2 + p.1 • ∫ s in (0 : ℝ)..1, Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))) = _
      rw [add_sub_add_left_eq_sub, ← smul_sub,
        ← intervalIntegral.integral_sub (hint_m (n + 1)) (hint_m n)]
    rw [hdiff_eq, norm_smul]
    set C_n : ℝ := (2 * R₀) * (1 / 2 : ℝ) ^ (n + 1)
    have hbd : ∀ s ∈ Ioc (0 : ℝ) 1,
        ‖Y_C (picardFlowIter Y_C (n + 1) ((s : ℂ) * p.1, p.2)) -
          Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))‖ ≤
          C_n * K * Real.exp (s * (K * ‖p.1‖)) := fun s hs ↦ by
      have hs' := Ioc_subset_Icc_self hs
      have hsp := hscale_D p hp s hs'
      have hlip := hYC_lip.dist_le_mul _ (mem_closedBall_zero_iff.mpr (hval_R₀ (n + 1) _ hsp))
        _ (mem_closedBall_zero_iff.mpr (hval_R₀ n _ hsp))
      rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm, dist_eq_norm] at hlip
      have hih := ih _ hsp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1,
        show K * (s * ‖p.1‖) = s * (K * ‖p.1‖) by ring] at hih
      have hLK : L * ((2 * R₀) * (1 / 2 : ℝ) ^ n) ≤ C_n * K := by
        have hpos_f : (0 : ℝ) ≤ (2 * R₀) * (1 / 2 : ℝ) ^ n := by positivity
        calc L * ((2 * R₀) * (1 / 2 : ℝ) ^ n)
            ≤ (L + 1 / 2) * ((2 * R₀) * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_right (by linarith) hpos_f
          _ = C_n * K := by dsimp [C_n, K]; rw [pow_succ]; ring
      calc ‖Y_C (picardFlowIter Y_C (n + 1) ((s : ℂ) * p.1, p.2)) -
              Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))‖
          ≤ L * ((2 * R₀) * (1 / 2 : ℝ) ^ n * Real.exp (s * (K * ‖p.1‖))) :=
            hlip.trans (mul_le_mul_of_nonneg_left hih hL_nn)
        _ = (L * ((2 * R₀) * (1 / 2 : ℝ) ^ n)) * Real.exp (s * (K * ‖p.1‖)) := by ring
        _ ≤ (C_n * K) * Real.exp (s * (K * ‖p.1‖)) :=
            mul_le_mul_of_nonneg_right hLK (Real.exp_pos _).le
    have hg_int : IntervalIntegrable
        (fun s : ℝ ↦ C_n * K * Real.exp (s * (K * ‖p.1‖))) volume 0 1 :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    calc ‖p.1‖ * ‖∫ s in (0 : ℝ)..1, _‖
        ≤ ‖p.1‖ * ∫ s in (0 : ℝ)..1, C_n * K * Real.exp (s * (K * ‖p.1‖)) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
              (Eventually.of_forall hbd) hg_int) (norm_nonneg _)
      _ = ∫ s in (0 : ℝ)..1, C_n * (K * ‖p.1‖) * Real.exp (s * (K * ‖p.1‖)) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      _ ≤ C_n * Real.exp (K * ‖p.1‖) := by
          rw [integral_exp_mul_eq]; linarith [show 0 ≤ C_n by positivity]

private lemma exists_holomorphic_picard_flow {Y_C : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    {r_Y R₀ T_max : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < r_Y) (hT : 0 < T_max)
    (hYC_an : AnalyticOnNhd ℂ Y_C (ball 0 r_Y)) (hYC0 : Y_C 0 = 0)
    (hYC_star : ∀ z, Y_C (star z) = star (Y_C z)) :
    ∃ δ > 0, δ ≤ R₀ ∧ ∃ u_lim : ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ),
      let D_C : Set (ℂ × (Fin 2 → ℂ)) := closedBall 0 T_max ×ˢ closedBall 0 δ
      AnalyticOnNhd ℂ u_lim (ball 0 T_max ×ˢ ball 0 δ) ∧
      (∀ p ∈ D_C, ‖u_lim p‖ ≤ R₀) ∧
      (∀ p ∈ D_C, u_lim (star p) = star (u_lim p)) ∧
      (∀ x ∈ closedBall (0 : Fin 2 → ℂ) δ, u_lim (0, x) = x) ∧
      (∀ τ ∈ closedBall (0 : ℂ) T_max, u_lim (τ, 0) = 0) ∧
      ∀ p ∈ D_C, u_lim p = p.2 + p.1 • ∫ s in (0 : ℝ)..1, Y_C (u_lim ((s : ℂ) * p.1, p.2)) := by
  classical
  obtain ⟨zL, _, hzL⟩ := (isCompact_closedBall (0 : Fin 2 → ℂ) R₀).exists_isMaxOn
    (nonempty_closedBall.mpr hR₀_pos.le) (continuous_norm.comp_continuousOn
      (hYC_an.fderiv.continuousOn.mono (closedBall_subset_ball hR₀_lt)))
  let L : ℝ := ‖fderiv ℂ Y_C zL‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  have hYC_lip : LipschitzOnWith L.toNNReal Y_C (closedBall 0 R₀) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℂ)
      (fun z hz ↦ (hYC_an z (closedBall_subset_ball hR₀_lt hz)).differentiableAt)
      (fun z hz ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL_nn]; exact hzL hz)
      (convex_closedBall 0 R₀)
  have hYC_norm : ∀ z ∈ closedBall (0 : Fin 2 → ℂ) R₀, ‖Y_C z‖ ≤ L * ‖z‖ := fun z hz ↦ by
    simpa [hYC0, Real.coe_toNNReal _ hL_nn] using
      hYC_lip.dist_le_mul z hz 0 (mem_closedBall_self hR₀_pos.le)
  let δ : ℝ := R₀ / (Real.exp (L * T_max) + 1)
  have hδ : 0 < δ := div_pos hR₀_pos (by positivity)
  have hδ_exp : δ * Real.exp (L * T_max) ≤ R₀ := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hR₀_pos]
  have hδ_le_R₀ : δ ≤ R₀ :=
    (le_mul_of_one_le_right hδ.le (Real.one_le_exp (mul_nonneg hL_nn hT.le))).trans hδ_exp
  let D_C : Set (ℂ × (Fin 2 → ℂ)) := closedBall 0 T_max ×ˢ closedBall 0 δ
  let U_C : Set (ℂ × (Fin 2 → ℂ)) := ball 0 T_max ×ˢ ball 0 δ
  have : CompactSpace ↥D_C := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall 0 T_max).prod (isCompact_closedBall 0 δ))
  have hprops := fun n ↦
    picardFlowIter_props hR₀_lt hL_nn hδ hδ_exp hYC_an hYC0 hYC_star hYC_norm n
  let U_seq : ℕ → C(↥D_C, Fin 2 → ℂ) := fun n ↦
    ⟨fun q ↦ picardFlowIter Y_C n q.val, continuousOn_iff_continuous_domRestrict.mp (hprops n).1⟩
  have hU_cauchy : CauchySeq U_seq := by
    set C_B : ℝ := 4 * R₀ * Real.exp ((2 * L + 1) * T_max)
    refine cauchySeq_of_le_geometric_two (C := C_B) fun n ↦ ?_
    rw [ContinuousMap.dist_le (by positivity)]; intro q; rw [dist_comm, dist_eq_norm]
    have hb := picardFlowIter_bielecki_diff hR₀_pos hR₀_lt hL_nn hδ hδ_exp
      hYC_an hYC0 hYC_star hYC_norm hYC_lip n q.val q.property
    calc ‖picardFlowIter Y_C (n + 1) q.val - picardFlowIter Y_C n q.val‖
        ≤ (2 * R₀) * (1 / 2 : ℝ) ^ n * Real.exp ((2 * L + 1) * T_max) :=
          hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.property.1) (by positivity)))
            (by positivity))
      _ = C_B / 2 / 2 ^ n := by dsimp [C_B]; rw [one_div, inv_pow]; ring
  obtain ⟨U_lim, hU_tendsto⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  let u_lim : ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun p ↦ if hp : p ∈ D_C then U_lim ⟨p, hp⟩ else 0
  have hu_pt : ∀ p (hp : p ∈ D_C),
      Tendsto (fun n ↦ picardFlowIter Y_C n p) atTop (𝓝 (u_lim p)) := fun p hp ↦ by
    simp only [u_lim, hp, ↓reduceDIte]
    exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp hU_tendsto).tendsto_at ⟨p, hp⟩
  have hu_an : AnalyticOnNhd ℂ u_lim U_C := by
    have hU_open : IsOpen U_C := isOpen_ball.prod isOpen_ball
    have hunif : TendstoUniformlyOn (picardFlowIter Y_C) u_lim atTop U_C := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU_tendsto ε hε
      filter_upwards [eventually_ge_atTop N] with n hn p hp
      have hpD : p ∈ D_C := ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩
      simp only [u_lim, hpD, ↓reduceDIte]; rw [dist_comm]
      exact (ContinuousMap.dist_apply_le_dist (f := U_seq n) (g := U_lim) ⟨p, hpD⟩).trans_lt
        (hN n hn)
    exact (hunif.differentiableOn (Eventually.of_forall fun n ↦ (hprops n).2.1.differentiableOn)
      hU_open).analyticOnNhd_of_finiteDimensional hU_open
  have hn_R₀ : ∀ n, ∀ p ∈ D_C, ‖picardFlowIter Y_C n p‖ ≤ R₀ := fun n p hp ↦
    ((hprops n).2.2.1 p hp).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.1) hL_nn) hδ.le).trans hδ_exp
  have hu_R₀ : ∀ p ∈ D_C, ‖u_lim p‖ ≤ R₀ := fun p hp ↦
    le_of_tendsto (hu_pt p hp).norm (Eventually.of_forall fun n ↦ hn_R₀ n p hp)
  have hu_star : ∀ p ∈ D_C, u_lim (star p) = star (u_lim p) := fun p hp ↦
    tendsto_nhds_unique (hu_pt (star p)
      ⟨by simpa [mem_closedBall_zero_iff] using hp.1,
       by simpa [mem_closedBall_zero_iff] using hp.2⟩)
      (((continuous_star.tendsto _).comp (hu_pt p hp)).congr fun n ↦
        ((hprops n).2.2.2.1 p hp).symm)
  have hu_zero_t : ∀ x ∈ closedBall (0 : Fin 2 → ℂ) δ, u_lim (0, x) = x := fun x hx ↦ by
    refine tendsto_nhds_unique (hu_pt (0, x) ⟨mem_closedBall_self hT.le, hx⟩)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    simp [picardFlowIter]
  have hu_zero_x : ∀ τ ∈ closedBall (0 : ℂ) T_max, u_lim (τ, 0) = 0 := fun τ hτ ↦
    tendsto_nhds_unique (hu_pt (τ, 0) ⟨hτ, mem_closedBall_self hδ.le⟩)
      (tendsto_const_nhds.congr fun n ↦ ((hprops n).2.2.2.2 τ hτ).symm)
  refine ⟨δ, hδ, hδ_le_R₀, u_lim, hu_an, hu_R₀, hu_star, hu_zero_t, hu_zero_x, fun p hp ↦ ?_⟩
  have hscale : ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ) * p.1, p.2) ∈ D_C := fun s hs ↦
    ⟨by rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_zero_iff.mp hp.1),
     hp.2⟩
  have hu_cont_D : ContinuousOn u_lim D_C :=
    continuousOn_iff_continuous_domRestrict.mpr
      (U_lim.continuous.congr fun q ↦ by simp [Set.domRestrict, u_lim, q.property])
  have hint_lim : IntervalIntegrable (fun s : ℝ ↦ Y_C (u_lim ((s : ℂ) * p.1, p.2))) volume 0 1 :=
    ((hYC_an.continuousOn.mono (closedBall_subset_ball hR₀_lt)).comp
      (hu_cont_D.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk
        continuous_const).continuousOn hscale)
      fun s hs ↦ mem_closedBall_zero_iff.mpr (hu_R₀ _ (hscale s hs))
      ).intervalIntegrable_of_Icc zero_le_one
  have hint_tendsto : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..1,
      Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, Y_C (u_lim ((s : ℂ) * p.1, p.2)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU_tendsto (ε / (L + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hint_n : IntervalIntegrable
        (fun s : ℝ ↦ Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))) volume 0 1 :=
      ((hYC_an.continuousOn.mono (closedBall_subset_ball hR₀_lt)).comp
        ((hprops n).1.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk
          continuous_const).continuousOn hscale)
        fun s hs ↦ mem_closedBall_zero_iff.mpr (hn_R₀ n _ (hscale s hs))
        ).intervalIntegrable_of_Icc zero_le_one
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_n hint_lim]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖Y_C (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2)) -
          Y_C (u_lim ((s : ℂ) * p.1, p.2))‖ ≤ L * dist (U_seq n) U_lim := fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hsp := hscale s (Ioc_subset_Icc_self hs)
      have hlip := hYC_lip.dist_le_mul _ (mem_closedBall_zero_iff.mpr (hn_R₀ n _ hsp))
        _ (mem_closedBall_zero_iff.mpr (hu_R₀ _ hsp))
      rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm] at hlip
      have hpt_le : dist (picardFlowIter Y_C n ((s : ℂ) * p.1, p.2))
          (u_lim ((s : ℂ) * p.1, p.2)) ≤ dist (U_seq n) U_lim := by
        simp only [u_lim, hsp, ↓reduceDIte]
        exact ContinuousMap.dist_apply_le_dist (f := U_seq n) (g := U_lim)
          ⟨((s : ℂ) * p.1, p.2), hsp⟩
      exact hlip.trans (mul_le_mul_of_nonneg_left hpt_le hL_nn)
    calc ‖∫ s in (0 : ℝ)..1, _‖
        ≤ L * dist (U_seq n) U_lim := by
          simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ ≤ (L + 1) * dist (U_seq n) U_lim := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_left (by simpa [dist_zero_right] using hN n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hu_pt p hp))
    (tendsto_const_nhds.add (hint_tendsto.const_smul p.1))

private lemma exists_analyticOnNhd_localFlow_zero_mapsTo {Y : ℝ × ℝ → ℝ × ℝ} {T_max r_out : ℝ}
    (hY : AnalyticAt ℝ Y (0, 0)) (hY0 : Y (0, 0) = (0, 0)) (hT : 0 < T_max)
    (hr_out : 0 < r_out) :
    ∃ δ > 0, δ ≤ r_out ∧ ∃ Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      AnalyticOnNhd ℝ Ψ (Ioo (-T_max) T_max ×ˢ Metric.ball (0, 0) δ) ∧
      (∀ t ∈ Ioo (-T_max) T_max, ∀ q ∈ Metric.ball (0, 0) δ,
        Ψ (t, q) ∈ Metric.ball (0, 0) r_out) ∧
      (∀ q ∈ Metric.ball (0, 0) δ, Ψ (0, q) = q) ∧
      (∀ t ∈ Ioo (-T_max) T_max, Ψ (t, (0, 0)) = (0, 0)) ∧
      ∀ q ∈ Metric.ball (0, 0) δ, ∀ t ∈ Ioo (-T_max) T_max,
        HasDerivAt (fun s ↦ Ψ (s, q)) (Y (Ψ (t, q))) t := by
  obtain ⟨r_Yr, hr_Yr, hY_ball⟩ := hY.exists_ball_analyticOnNhd
  let Y_pi : (Fin 2 → ℝ) → (Fin 2 → ℝ) := toPi2R ∘ Y ∘ fromPi2R
  have hY_pi : AnalyticAt ℝ Y_pi 0 :=
    (toPi2R.analyticAt _).comp (hY.comp_of_eq (fromPi2R.analyticAt 0) rfl)
  obtain ⟨r_Y, hr_Y, Y_C, hYC_an_raw, hYC_real, hYC_star⟩ := hY_pi.exists_complexification_pi
  have hYC_an : AnalyticOnNhd ℂ Y_C (ball 0 r_Y) :=
    (show (fun _ : Fin 2 ↦ ((0 : ℝ) : ℂ)) = 0 by ext; simp) ▸ hYC_an_raw
  have hYC0 : Y_C 0 = 0 := by
    have h0 := hYC_real 0 (mem_ball_self hr_Y)
    rw [show (fun i : Fin 2 ↦ (((0 : Fin 2 → ℝ) i : ℝ) : ℂ)) = 0 by ext; simp] at h0
    rw [h0]; ext k; fin_cases k <;> simp [Y_pi, toPi2R, fromPi2R, hY0]
  let R₀ : ℝ := min (min (r_Y / 2) (r_Yr / 2)) (r_out / 2)
  have hR₀_pos : 0 < R₀ := lt_min (lt_min (half_pos hr_Y) (half_pos hr_Yr)) (half_pos hr_out)
  have hR₀_lt : R₀ < r_Y := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_Y)
  have hR₀_lt_Yr : R₀ < r_Yr :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_Yr)
  have hR₀_lt_out : R₀ < r_out := (min_le_right _ _).trans_lt (half_lt_self hr_out)
  obtain ⟨δ, hδ, hδ_le_R₀, u_lim, hu_an, hu_R₀, hu_star, hu_zero_t, hu_zero_x, hu_eq⟩ :=
    exists_holomorphic_picard_flow hR₀_pos hR₀_lt hT hYC_an hYC0 hYC_star
  let D_C : Set (ℂ × (Fin 2 → ℂ)) := closedBall 0 T_max ×ˢ closedBall 0 δ
  let embFlow : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℂ × (Fin 2 → ℂ)) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod
      ((embPi2C.comp toPi2R).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ rePi2R (u_lim (embFlow p))
  have hemb_U : ∀ p ∈ Ioo (-T_max) T_max ×ˢ Metric.ball (0, 0) δ,
      embFlow p ∈ ball (0 : ℂ) T_max ×ˢ ball (0 : Fin 2 → ℂ) δ := by
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    refine ⟨?_, ?_⟩
    · simp only [embFlow, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', Complex.ofRealCLM_apply, mem_ball_zero_iff,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr ht
    · simp only [embFlow, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', mem_ball_zero_iff, norm_embPi2C, norm_toPi2R]
      exact mem_ball_zero_iff.mp hq
  have hΨ_an : AnalyticOnNhd ℝ Ψ (Ioo (-T_max) T_max ×ˢ Metric.ball (0, 0) δ) := fun p hp ↦
    (rePi2R.analyticAt _).comp
      (((hu_an _ (hemb_U p hp)).restrictScalars (𝕜 := ℝ)).comp (embFlow.analyticAt p))
  have hΨ_real_eq : ∀ p ∈ Ioo (-T_max) T_max ×ˢ Metric.ball (0, 0) δ,
      embPi2C (toPi2R (Ψ p)) = u_lim (embFlow p) ∧ ‖Ψ p‖ ≤ R₀ := by
    intro p hp
    have hpD : embFlow p ∈ D_C :=
      ⟨ball_subset_closedBall (hemb_U p hp).1, ball_subset_closedBall (hemb_U p hp).2⟩
    have hst_p : star (embFlow p) = embFlow p := by
      ext
      · simp [embFlow]
      · simp [embFlow, embPi2C]
    have hst_u : star (u_lim (embFlow p)) = u_lim (embFlow p) := by
      rw [← hu_star _ hpD, hst_p]
    have hemb_eq : embPi2C (toPi2R (Ψ p)) = u_lim (embFlow p) := by
      ext i
      have hre := Complex.conj_eq_iff_re.mp (congrFun hst_u i)
      fin_cases i <;> simpa [Ψ, rePi2R, toPi2R, embPi2C] using hre
    exact ⟨hemb_eq, by rw [← norm_toPi2R, ← norm_embPi2C, hemb_eq]; exact hu_R₀ _ hpD⟩
  have hΨ_maps : ∀ t ∈ Ioo (-T_max) T_max, ∀ q ∈ Metric.ball (0, 0) δ,
      Ψ (t, q) ∈ Metric.ball (0, 0) r_out := fun t ht q hq ↦
    mem_ball_zero_iff.mpr ((hΨ_real_eq (t, q) ⟨ht, hq⟩).2.trans_lt hR₀_lt_out)
  have hΨ0_q : ∀ q ∈ Metric.ball (0, 0) δ, Ψ (0, q) = q := fun q hq ↦ by
    have h0q : embFlow (0, q) = ((0 : ℂ), embPi2C (toPi2R q)) := by ext <;> simp [embFlow]
    have hqx : embPi2C (toPi2R q) ∈ closedBall (0 : Fin 2 → ℂ) δ := by
      rw [mem_closedBall_zero_iff, norm_embPi2C, norm_toPi2R]
      exact (mem_ball_zero_iff.mp hq).le
    dsimp only [Ψ]; rw [h0q, hu_zero_t _ hqx, rePi2R_embPi2C_toPi2R]
  have hΨt_0 : ∀ t ∈ Ioo (-T_max) T_max, Ψ (t, (0, 0)) = (0, 0) := fun t ht ↦ by
    have ht0 : embFlow (t, (0, 0)) = ((t : ℂ), 0) := by
      ext
      · simp [embFlow]
      · rename_i i; fin_cases i <;> simp [embFlow, embPi2C, toPi2R]
    have ht_ball : (t : ℂ) ∈ closedBall (0 : ℂ) T_max := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.mpr ht).le
    dsimp only [Ψ]; rw [ht0, hu_zero_x _ ht_ball]; simp [rePi2R]
  refine ⟨δ, hδ, hδ_le_R₀.trans hR₀_lt_out.le, Ψ, hΨ_an, hΨ_maps, hΨ0_q, hΨt_0,
    fun q hq t₀ ht₀ ↦ ?_⟩
  have hY_cont : ContinuousOn (fun σ : ℝ ↦ Y (Ψ (σ, q))) (Ioo (-T_max) T_max) :=
    hY_ball.continuousOn.comp
      (hΨ_an.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun σ hσ ↦ ⟨hσ, hq⟩)
      fun σ hσ ↦ mem_ball_zero_iff.mpr ((hΨ_real_eq (σ, q) ⟨hσ, hq⟩).2.trans_lt hR₀_lt_Yr)
  have hΨ_int_eq : ∀ t ∈ Ioo (-T_max) T_max,
      Ψ (t, q) = q + ∫ σ in (0 : ℝ)..t, Y (Ψ (σ, q)) := fun t ht ↦ by
    have hpD : embFlow (t, q) ∈ D_C :=
      ⟨ball_subset_closedBall (hemb_U (t, q) ⟨ht, hq⟩).1,
       ball_subset_closedBall (hemb_U (t, q) ⟨ht, hq⟩).2⟩
    have hueq := congrArg rePi2R (hu_eq (embFlow (t, q)) hpD)
    have hscale_real : ∀ s ∈ Icc (0 : ℝ) 1, s * t ∈ Ioo (-T_max) T_max := fun s hs ↦ by
      rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt (abs_lt.mpr ht)
    have hcongr : (∫ s in (0 : ℝ)..1,
        Y_C (u_lim ((s : ℂ) * (embFlow (t, q)).1, (embFlow (t, q)).2))) =
        ∫ s in (0 : ℝ)..1, embPi2C (toPi2R (Y (Ψ (s * t, q)))) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hst_emb : ((s : ℂ) * (embFlow (t, q)).1, (embFlow (t, q)).2) = embFlow (s * t, q) := by
        ext <;> simp [embFlow]
      obtain ⟨hemb_Ψ, hnorm_Ψ⟩ := hΨ_real_eq (s * t, q) ⟨hscale_real s hs, hq⟩
      have hmem_Y : toPi2R (Ψ (s * t, q)) ∈ ball (0 : Fin 2 → ℝ) r_Y := by
        rw [mem_ball_zero_iff, norm_toPi2R]; exact hnorm_Ψ.trans_lt hR₀_lt
      rw [hst_emb, ← hemb_Ψ]
      have hYr := hYC_real (toPi2R (Ψ (s * t, q))) hmem_Y
      have hemb_fn : embPi2C (toPi2R (Ψ (s * t, q))) = fun i ↦ (toPi2R (Ψ (s * t, q)) i : ℂ) := by
        ext i; simp [embPi2C]
      rw [hemb_fn, hYr]
      ext k; simp [embPi2C, Y_pi, fromPi2R_toPi2R]
    have hint_s : IntervalIntegrable
        (fun s : ℝ ↦ embPi2C (toPi2R (Y (Ψ (s * t, q))))) volume 0 1 :=
      ((embPi2C.comp toPi2R).continuous.comp_continuousOn
        (hY_cont.comp (continuous_id.mul continuous_const).continuousOn hscale_real)
        ).intervalIntegrable_of_Icc zero_le_one
    have hsmul_re : ∀ (c : ℝ) (v : Fin 2 → ℂ), rePi2R ((c : ℂ) • v) = c • rePi2R v :=
      fun c v ↦ by ext <;> simp [rePi2R]
    change Ψ (t, q) = _ at hueq
    rw [map_add, hcongr, show (embFlow (t, q)).2 = embPi2C (toPi2R q) from rfl,
      rePi2R_embPi2C_toPi2R, show (embFlow (t, q)).1 = (t : ℂ) from rfl, hsmul_re,
      ← rePi2R.intervalIntegral_comp_comm hint_s] at hueq
    simp only [rePi2R_embPi2C_toPi2R] at hueq
    rw [hueq, intervalIntegral.smul_integral_comp_mul_right (fun σ ↦ Y (Ψ (σ, q))) t,
      zero_mul, one_mul]
  have hsub_uIcc : uIcc 0 t₀ ⊆ Ioo (-T_max) T_max :=
    (convex_Ioo (-T_max) T_max).ordConnected.uIcc_subset ⟨by linarith, hT⟩ ht₀
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hY_cont.mono hsub_uIcc).intervalIntegrable
    (hY_cont.stronglyMeasurableAtFilter isOpen_Ioo t₀ ht₀)
    ((hY_cont t₀ ht₀).continuousAt (isOpen_Ioo.mem_nhds ht₀))
  exact (hftc.const_add q).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun t ht ↦ hΨ_int_eq t ht)

/-- **Jointly real-analytic local flow around an equilibrium**: given a planar vector field
`Y : ℝ × ℝ → ℝ × ℝ` real-analytic at `(0, 0)` with `Y (0, 0) = (0, 0)` and any `T_max > 0`, there
exist `δ > 0` and `Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ` jointly real-analytic on
`Ioo (-T_max) T_max ×ˢ Metric.ball (0, 0) δ` satisfying `Ψ (0, q) = q`, `Ψ (t, (0, 0)) = (0, 0)`,
and `∂_t Ψ (t, q) = Y (Ψ (t, q))`. -/
theorem exists_analyticOnNhd_localFlow_zero {Y : ℝ × ℝ → ℝ × ℝ} {T_max : ℝ}
    (hY : AnalyticAt ℝ Y (0, 0)) (hY0 : Y (0, 0) = (0, 0)) (hT : 0 < T_max) :
    ∃ δ > 0, ∃ Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      AnalyticOnNhd ℝ Ψ (Ioo (-T_max) T_max ×ˢ Metric.ball (0, 0) δ) ∧
      (∀ q ∈ Metric.ball (0, 0) δ, Ψ (0, q) = q) ∧
      (∀ t ∈ Ioo (-T_max) T_max, Ψ (t, (0, 0)) = (0, 0)) ∧
      ∀ q ∈ Metric.ball (0, 0) δ, ∀ t ∈ Ioo (-T_max) T_max,
        HasDerivAt (fun s ↦ Ψ (s, q)) (Y (Ψ (t, q))) t := by
  obtain ⟨δ, hδ, _, Ψ, hΨ_an, _, hΨ0, hΨt0, hΨ_ode⟩ :=
    exists_analyticOnNhd_localFlow_zero_mapsTo hY hY0 hT zero_lt_one
  exact ⟨δ, hδ, Ψ, hΨ_an, hΨ0, hΨt0, hΨ_ode⟩

end LocalAnalyticFlow

/-! ### 2. Bochner $S^1$-Averaging Linearization of $2\pi$-Periodic Planar Centers -/

section BochnerCircleAveraging

private noncomputable def planarSymplecticJ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

private noncomputable def planarRotCLM (θ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  Real.cos θ • ContinuousLinearMap.id ℝ (ℝ × ℝ) + Real.sin θ • planarSymplecticJ

private lemma planarRotCLM_apply (θ : ℝ) (w : ℝ × ℝ) :
    planarRotCLM θ w =
      (w.1 * Real.cos θ + w.2 * Real.sin θ, -w.1 * Real.sin θ + w.2 * Real.cos θ) := by
  ext <;> simp [planarRotCLM, planarSymplecticJ] <;> ring

private lemma planarRotCLM_zero : planarRotCLM 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [planarRotCLM, planarSymplecticJ]

private lemma planarRotCLM_comp (θ₁ θ₂ : ℝ) :
    (planarRotCLM θ₁).comp (planarRotCLM θ₂) = planarRotCLM (θ₁ + θ₂) := by
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [planarRotCLM_apply, Real.cos_add, Real.sin_add] <;> ring

private lemma planarRotCLM_neg_add_two_pi (s : ℝ) :
    planarRotCLM (-(s + 2 * Real.pi)) = planarRotCLM (-s) := by
  apply ContinuousLinearMap.ext; intro v
  rw [planarRotCLM_apply, planarRotCLM_apply, show -(s + 2 * Real.pi) = -s - 2 * Real.pi by ring,
    Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private lemma planarRotCLM_sq_sum (θ : ℝ) (w : ℝ × ℝ) :
    (planarRotCLM θ w).1 ^ 2 + (planarRotCLM θ w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  rw [planarRotCLM_apply]; linear_combination (w.1 ^ 2 + w.2 ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma hasDerivAt_planarRotCLM_apply (θ : ℝ) (w : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ ↦ planarRotCLM s w) (planarSymplecticJ (planarRotCLM θ w)) θ := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ w.1 * Real.cos s + w.2 * Real.sin s)
      (-w.1 * Real.sin θ + w.2 * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul w.1).add
      ((Real.hasDerivAt_sin θ).const_mul w.2)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ -w.1 * Real.sin s + w.2 * Real.cos s)
      (-(w.1 * Real.cos θ + w.2 * Real.sin θ)) θ :=
    (((Real.hasDerivAt_sin θ).const_mul (-w.1)).add
      ((Real.hasDerivAt_cos θ).const_mul w.2)).congr_deriv (by ring)
  simpa [planarRotCLM_apply, planarSymplecticJ] using hd1.prodMk hd2

private lemma analyticAt_planarRotCLM_neg {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {p : ℝ × (ℝ × ℝ)}
    (hΨ : AnalyticAt ℝ Ψ p) :
    AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) ↦ planarRotCLM (-x.1) (Ψ x)) p := by
  have hcos : AnalyticAt ℝ Real.cos (-p.1) :=
    ((Complex.reCLM.analyticAt _).comp (((Complex.differentiable_cos.differentiableOn.analyticOnNhd
      isOpen_univ _ (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt (-p.1)))).congr
      (Eventually.of_forall Complex.cos_ofReal_re)
  have hsin : AnalyticAt ℝ Real.sin (-p.1) :=
    ((Complex.reCLM.analyticAt _).comp (((Complex.differentiable_sin.differentiableOn.analyticOnNhd
      isOpen_univ _ (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt (-p.1)))).congr
      (Eventually.of_forall Complex.sin_ofReal_re)
  have hneg : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) ↦ -x.1) p := analyticAt_fst.neg
  have hc : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) ↦ Real.cos (-x.1)) p := hcos.comp_of_eq hneg rfl
  have hs : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) ↦ Real.sin (-x.1)) p := hsin.comp_of_eq hneg rfl
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hΨ
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hΨ
  exact (((h1.mul hc).add (h2.mul hs)).prod ((h1.neg.mul hs).add (h2.mul hc))).congr
    (Eventually.of_forall fun x ↦ (planarRotCLM_apply (-x.1) (Ψ x)).symm)

private lemma localFlow_eq_integralCurve_on_Ioo {Y : ℝ × ℝ → ℝ × ℝ} {U₀ : Set (ℝ × ℝ)}
    {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {a : ℝ}
    (hY : AnalyticOnNhd ℝ Y U₀) (ha : 0 < a) (hΨ0 : Ψ (0, q) = q)
    (hΨ_ode : ∀ t ∈ Ioo (-a) a, HasDerivAt (fun s ↦ Ψ (s, q)) (Y (Ψ (t, q))) t)
    (hγ : IsPlanarIntegralCurveIn Y U₀ q γ) :
    ∀ t ∈ Ioo (-a) a, Ψ (t, q) = γ t := by
  rw [isPlanarIntegralCurveIn_iff] at hγ
  let I : Set ℝ := Ioo (-a) a
  have hΨ_c : Continuous fun t : ↥I ↦ Ψ (t.val, q) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hΨ_ode t.val t.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have hγ_c : Continuous fun t : ↥I ↦ γ t.val :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hγ.2.2 t).continuousAt).comp continuous_subtypeVal
  let S : Set ↥I := {t : ↥I | Ψ (t.val, q) = γ t.val}
  have hS_open : IsOpen S := isOpen_iff_eventually.mpr fun t₀ (ht₀ : Ψ (t₀.val, q) = γ t₀.val) ↦ by
    obtain ⟨K, V, hV_nhds, hLip⟩ :=
      ((hY (γ t₀.val) (hγ.2.1 t₀.val)).contDiffAt (n := (1 : ℕ))).exists_lipschitzOnWith
    have hΨV := (eventually_of_mem (isOpen_Ioo.mem_nhds t₀.property) hΨ_ode).and
      ((hΨ_ode t₀.val t₀.property).continuousAt.preimage_mem_nhds (ht₀ ▸ hV_nhds))
    have hγV := (Eventually.of_forall hγ.2.2).and
      ((hγ.2.2 t₀.val).continuousAt.preimage_mem_nhds hV_nhds)
    exact continuous_subtypeVal.continuousAt.eventually <|
      ODE_solution_unique_of_eventually (v := fun _ ↦ Y) (s := fun _ ↦ V)
        (Eventually.of_forall fun _ ↦ hLip) hΨV hγV ht₀
  have : PreconnectedSpace ↥I := Subtype.preconnectedSpace isPreconnected_Ioo
  have hSuniv : S = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hΨ_c hγ_c, hS_open⟩ ⟨⟨0, ⟨by linarith, ha⟩⟩, hΨ0.trans hγ.1.symm⟩
  exact fun t ht ↦ (hSuniv.symm ▸ mem_univ (⟨t, ht⟩ : ↥I) : (⟨t, ht⟩ : ↥I) ∈ S)

private lemma analyticOnNhd_bochner_average {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {δ : ℝ}
    (hΨ_an : AnalyticOnNhd ℝ Ψ (Ioo (-(4 * Real.pi)) (4 * Real.pi) ×ˢ Metric.ball (0, 0) δ)) :
    AnalyticOnNhd ℝ
      (fun q : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi),
        planarRotCLM (-s) (Ψ (s, q)))
      (Metric.ball (0, 0) δ) := by
  let W_R : Set (ℝ × (ℝ × ℝ)) := Ioo (-(4 * Real.pi)) (4 * Real.pi) ×ˢ Metric.ball (0, 0) δ
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x ↦ planarRotCLM (-x.1) (Ψ x)
  have hG_an : AnalyticOnNhd ℝ G W_R := fun x hx ↦ analyticAt_planarRotCLM_neg (hΨ_an x hx)
  let toPi3 : (ℝ × (ℝ × ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      else if i = 1 then
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let fromPi3 : (Fin 3 → ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
    (ContinuousLinearMap.proj (0 : Fin 3)).prod
      ((ContinuousLinearMap.proj (1 : Fin 3)).prod (ContinuousLinearMap.proj (2 : Fin 3)))
  have hfrom_to3 : ∀ x : ℝ × (ℝ × ℝ), fromPi3 (toPi3 x) = x := fun x ↦ by
    ext <;> simp [toPi3, fromPi3]
  let U3 : Set (Fin 3 → ℝ) := fromPi3 ⁻¹' W_R
  have hU3_open : IsOpen U3 := (isOpen_Ioo.prod isOpen_ball).preimage fromPi3.continuous
  let G_pi : (Fin 3 → ℝ) → (Fin 2 → ℝ) := toPi2R ∘ G ∘ fromPi3
  have hGpi_an : AnalyticOnNhd ℝ G_pi U3 := fun y hy ↦
    (toPi2R.analyticAt _).comp ((hG_an (fromPi3 y) hy).comp (fromPi3.analyticAt y))
  obtain ⟨W_C, _, hWC_real, _, G_C, hGC_an, hGC_real, _⟩ :=
    hGpi_an.exists_complexification_pi hU3_open
  let joinC : ((Fin 2 → ℂ) × ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) ℂ
      else if i = 1 then
        (ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) ℂ)
      else (ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) ℂ)
  let f_C : (Fin 2 → ℂ) × ℂ → (Fin 2 → ℂ) := G_C ∘ joinC
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) (2 * Real.pi)
  let φ : ℝ → ℂ := fun s ↦ ((max 0 (min (2 * Real.pi) s) : ℝ) : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφK : ∀ s : ℝ, φ s ∈ K := fun s ↦
    ⟨max 0 (min (2 * Real.pi) s),
      ⟨le_max_left _ _, max_le Real.two_pi_pos.le (min_le_left _ _)⟩, rfl⟩
  have hg_int : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (continuousOn_const.integrableOn_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).mono_set
      Ioc_subset_Icc_self
  have hjoin_real : ∀ (s : ℝ) (q : ℝ × ℝ),
      joinC (embPi2C (toPi2R q), (s : ℂ)) = fun i ↦ (toPi3 (s, q) i : ℂ) := fun s q ↦ by
    ext i; fin_cases i <;> simp [joinC, embPi2C, toPi2R, toPi3]
  intro q₀ hq₀
  have hf_an : ∀ y ∈ K, AnalyticAt ℂ f_C (embPi2C (toPi2R q₀), y) := by
    rintro _ ⟨s, hs, rfl⟩
    have hmem_U3 : toPi3 (s, q₀) ∈ U3 := by
      change fromPi3 (toPi3 (s, q₀)) ∈ W_R; rw [hfrom_to3]
      exact ⟨⟨by linarith [hs.1, Real.two_pi_pos], by linarith [hs.2, Real.two_pi_pos]⟩, hq₀⟩
    exact (hGC_an _ (by rw [hjoin_real]; exact (hWC_real _).mpr hmem_U3)).comp (joinC.analyticAt _)
  have hint_C := TauCeti.analyticAt_integral_smul
    (isCompact_Icc.image Complex.continuous_ofReal) hφ_cont hφK hf_an hg_int
  have hcomp_R : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ •
      rePi2R (∫ s in Ioc 0 (2 * Real.pi), (1 : ℂ) • f_C (embPi2C (toPi2R q), φ s))) q₀ :=
    (analyticAt_const (v := (2 * Real.pi)⁻¹)).smul ((rePi2R.analyticAt _).comp_of_eq
      ((hint_C.restrictScalars (𝕜 := ℝ)).comp_of_eq ((embPi2C.comp toPi2R).analyticAt q₀) rfl) rfl)
  refine hcomp_R.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hq₀] with q hq
  congr 1
  have hG_cont : ContinuousOn (fun s : ℝ ↦ G (s, q)) (Icc 0 (2 * Real.pi)) :=
    hG_an.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦
      ⟨⟨by linarith [hs.1, Real.two_pi_pos], by linarith [hs.2, Real.two_pi_pos]⟩, hq⟩
  have hint_emb : IntervalIntegrable (fun s : ℝ ↦ embPi2C (toPi2R (G (s, q))))
      volume 0 (2 * Real.pi) :=
    ((embPi2C.comp toPi2R).continuous.comp_continuousOn hG_cont).intervalIntegrable_of_Icc
      Real.two_pi_pos.le
  have hcongr_Ioc : (∫ s in Ioc 0 (2 * Real.pi), (1 : ℂ) • f_C (embPi2C (toPi2R q), φ s)) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), embPi2C (toPi2R (G (s, q))) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hφs : φ s = (s : ℂ) := by simp [φ, min_eq_right hs.2, max_eq_right hs.1.le]
    have hmem_U3 : toPi3 (s, q) ∈ U3 := by
      change fromPi3 (toPi3 (s, q)) ∈ W_R; rw [hfrom_to3]
      exact ⟨⟨by linarith [hs.1, Real.two_pi_pos], by linarith [hs.2, Real.two_pi_pos]⟩, hq⟩
    simp only [one_smul, f_C, Function.comp_apply, hφs, hjoin_real, hGC_real _ hmem_U3]
    ext k; simp [embPi2C, G_pi, hfrom_to3]
  rw [hcongr_Ioc, ← rePi2R.intervalIntegral_comp_comm hint_emb]
  exact intervalIntegral.integral_congr fun s _ ↦ rePi2R_embPi2C_toPi2R (G (s, q))

private lemma planarRotCLM_neg_fderiv_localFlow_zero {Y : ℝ × ℝ → ℝ × ℝ} {U₀ : Set (ℝ × ℝ)}
    {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {δ : ℝ}
    (h0 : (0, 0) ∈ U₀) (hY : AnalyticOnNhd ℝ Y U₀)
    (hDY : ∀ v : ℝ × ℝ, fderiv ℝ Y (0, 0) v = (v.2, -v.1)) (hδ : 0 < δ)
    (hΨ_an : AnalyticOnNhd ℝ Ψ (Ioo (-(4 * Real.pi)) (4 * Real.pi) ×ˢ Metric.ball (0, 0) δ))
    (hΨ0 : ∀ q ∈ Metric.ball (0, 0) δ, Ψ (0, q) = q)
    (hΨt0 : ∀ t ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi), Ψ (t, (0, 0)) = (0, 0))
    (hΨ_ode : ∀ q ∈ Metric.ball (0, 0) δ, ∀ t ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi),
      HasDerivAt (fun s ↦ Ψ (s, q)) (Y (Ψ (t, q))) t)
    {s : ℝ} (hs : s ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi)) (v : ℝ × ℝ) :
    planarRotCLM (-s) (fderiv ℝ Ψ (s, (0, 0)) (0, v)) = v := by
  let I : Set ℝ := Ioo (-(4 * Real.pi)) (4 * Real.pi)
  have h0_ball : (0 : ℝ × ℝ) ∈ Metric.ball (0, 0) δ := mem_ball_self hδ
  let e_t : ℝ × (ℝ × ℝ) := (1, 0)
  have hΨ_dt : ∀ τ ∈ I, ∀ q ∈ Metric.ball (0, 0) δ, fderiv ℝ Ψ (τ, q) e_t = Y (Ψ (τ, q)) :=
    fun τ hτ q hq ↦ by
      have hd1 : HasDerivAt (fun σ : ℝ ↦ Ψ (σ, q)) (fderiv ℝ Ψ (τ, q) e_t) τ :=
        (hΨ_an (τ, q) ⟨hτ, hq⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt τ
          ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ q))
      exact hd1.unique (hΨ_ode q hq τ hτ)
  let g : ℝ → ℝ × ℝ := fun τ ↦ planarRotCLM (-τ) (fderiv ℝ Ψ (τ, 0) (0, v))
  have hg_deriv : ∀ τ ∈ I, HasDerivAt g 0 τ := fun τ hτ ↦ by
    have hΨ_c2 : ContDiffAt ℝ (2 : ℕ) Ψ (τ, 0) :=
      (hΨ_an (τ, 0) ⟨hτ, h0_ball⟩).contDiffAt
    have hdfΨ_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) (τ, 0) :=
      (hΨ_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hsymm : fderiv ℝ (fderiv ℝ Ψ) (τ, 0) e_t (0, v) =
        fderiv ℝ (fderiv ℝ Ψ) (τ, 0) (0, v) e_t :=
      (hΨ_c2.isSymmSndFDerivAt (by simp)).eq e_t (0, v)
    have hd_q1 : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ Ψ (τ, q) e_t)
        (((ContinuousLinearMap.apply ℝ (ℝ × ℝ) e_t).comp (fderiv ℝ (fderiv ℝ Ψ) (τ, 0))).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) 0 :=
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) e_t).hasFDerivAt.comp (τ, 0)
        hdfΨ_diff.hasFDerivAt).comp 0 (hasFDerivAt_prodMk_right τ 0)
    have hd_q2 : HasFDerivAt (fun q : ℝ × ℝ ↦ Y (Ψ (τ, q)))
        ((fderiv ℝ Y 0).comp ((fderiv ℝ Ψ (τ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))))
        0 := by
      have hY_d : HasFDerivAt Y (fderiv ℝ Y 0) (Ψ (τ, 0)) := by
        change HasFDerivAt Y (fderiv ℝ Y (0, 0)) (Ψ (τ, (0, 0)))
        rw [hΨt0 τ hτ]; exact (hY (0, 0) h0).differentiableAt.hasFDerivAt
      exact hY_d.comp 0 ((hΨ_an (τ, 0) ⟨hτ, h0_ball⟩).differentiableAt.hasFDerivAt.comp
        0 (hasFDerivAt_prodMk_right τ 0))
    have hq_eq : (fun q : ℝ × ℝ ↦ Y (Ψ (τ, q))) =ᶠ[𝓝 0]
        fun q ↦ fderiv ℝ Ψ (τ, q) e_t :=
      eventually_of_mem (ball_mem_nhds (0, 0) hδ) fun q hq ↦ (hΨ_dt τ hτ q hq).symm
    have hval_q := DFunLike.congr_fun ((hd_q1.congr_of_eventuallyEq hq_eq).unique hd_q2) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inr_apply] at hval_q
    let u : ℝ → ℝ × ℝ := fun σ ↦ fderiv ℝ Ψ (σ, 0) (0, v)
    have hu_hd : HasDerivAt u ((u τ).2, -(u τ).1) τ := by
      have hd_u : HasDerivAt u (fderiv ℝ (fderiv ℝ Ψ) (τ, 0) e_t (0, v)) τ := by
        simpa [u, e_t, Function.comp_def] using
          ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), v)).hasFDerivAt.comp (τ, 0)
            hdfΨ_diff.hasFDerivAt).comp_hasDerivAt τ
            ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ (0 : ℝ × ℝ)))
      refine hd_u.congr_deriv ?_
      rw [hsymm, hval_q]; exact hDY (u τ)
    have hc : HasDerivAt (fun σ : ℝ ↦ Real.cos (-σ)) (Real.sin (-τ)) τ :=
      ((hasDerivAt_neg τ).cos).congr_deriv (by ring)
    have hsin : HasDerivAt (fun σ : ℝ ↦ Real.sin (-σ)) (-Real.cos (-τ)) τ :=
      ((hasDerivAt_neg τ).sin).congr_deriv (by ring)
    have hu1 : HasDerivAt (fun σ : ℝ ↦ (u σ).1) (u τ).2 τ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hu_hd
    have hu2 : HasDerivAt (fun σ : ℝ ↦ (u σ).2) (-(u τ).1) τ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hu_hd
    have hu1_neg : HasDerivAt (fun σ : ℝ ↦ -(u σ).1) (-(u τ).2) τ := hu1.neg
    have hg1 : HasDerivAt (fun σ : ℝ ↦ (u σ).1 * Real.cos (-σ) + (u σ).2 * Real.sin (-σ)) 0 τ :=
      ((hu1.mul hc).add (hu2.mul hsin)).congr_deriv (by ring)
    have hg2 : HasDerivAt (fun σ : ℝ ↦ -(u σ).1 * Real.sin (-σ) + (u σ).2 * Real.cos (-σ)) 0 τ :=
      ((hu1_neg.mul hsin).add (hu2.mul hc)).congr_deriv (by ring)
    exact (hg1.prodMk hg2).congr_of_eventuallyEq
      (Eventually.of_forall fun σ ↦ planarRotCLM_apply (-σ) (u σ))
  have h0_I : (0 : ℝ) ∈ I := ⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ ↦ (hg_deriv τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hg_deriv τ hτ).deriv) hs h0_I
  have hg0 : g 0 = v := by
    have hd0 := (hΨ_an (0, 0) ⟨h0_I, h0_ball⟩).differentiableAt.hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℝ × ℝ))
    have hid := (hd0.congr_of_eventuallyEq
      (eventually_of_mem (ball_mem_nhds (0, 0) hδ) fun q hq ↦ (hΨ0 q hq).symm)).unique
      (hasFDerivAt_id 0)
    dsimp only [g]; rw [neg_zero, planarRotCLM_zero]; simpa using DFunLike.congr_fun hid v
  exact hconst.trans hg0

private lemma fderiv_bochner_average_zero {Y : ℝ × ℝ → ℝ × ℝ} {U₀ : Set (ℝ × ℝ)}
    {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {δ : ℝ} (h0 : (0, 0) ∈ U₀) (hY : AnalyticOnNhd ℝ Y U₀)
    (hDY : ∀ v : ℝ × ℝ, fderiv ℝ Y (0, 0) v = (v.2, -v.1)) (hδ : 0 < δ)
    (hΨ_an : AnalyticOnNhd ℝ Ψ (Ioo (-(4 * Real.pi)) (4 * Real.pi) ×ˢ Metric.ball (0, 0) δ))
    (hΨ0 : ∀ q ∈ Metric.ball (0, 0) δ, Ψ (0, q) = q)
    (hΨt0 : ∀ t ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi), Ψ (t, (0, 0)) = (0, 0))
    (hΨ_ode : ∀ q ∈ Metric.ball (0, 0) δ, ∀ t ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi),
      HasDerivAt (fun s ↦ Ψ (s, q)) (Y (Ψ (t, q))) t) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi),
      planarRotCLM (-s) (Ψ (s, q))) (0, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  let r₁ : ℝ := δ / 2
  have hr₁ : 0 < r₁ := half_pos hδ
  have hK_sub : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ q ∈ closedBall ((0, 0) : ℝ × ℝ) r₁,
      (s, q) ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi) ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) δ :=
    fun s hs q hq ↦ ⟨⟨by linarith [hs.1, Real.two_pi_pos], by linarith [hs.2, Real.two_pi_pos]⟩,
      closedBall_subset_ball (half_lt_self hδ) hq⟩
  let G : (ℝ × ℝ) → ℝ → ℝ × ℝ := fun q s ↦ planarRotCLM (-s) (Ψ (s, q))
  let G' : (ℝ × ℝ) → ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun q s ↦
    (planarRotCLM (-s)).comp ((fderiv ℝ Ψ (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
  obtain ⟨zM, _, hzM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi) |>.prod
    (isCompact_closedBall ((0, 0) : ℝ × ℝ) r₁)).exists_isMaxOn
    ⟨(0, (0, 0)), ⟨left_mem_Icc.mpr Real.two_pi_pos.le, mem_closedBall_self hr₁.le⟩⟩
    (continuous_norm.comp_continuousOn (hΨ_an.fderiv.continuousOn.mono
      fun p hp ↦ hK_sub p.1 hp.1 p.2 hp.2))
  let M : ℝ := ‖fderiv ℝ Ψ zM‖
  let B : ℝ := (1 + ‖planarSymplecticJ‖) * M * ‖ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)‖
  have hrot_le : ∀ s : ℝ, ‖planarRotCLM (-s)‖ ≤ 1 + ‖planarSymplecticJ‖ := fun s ↦ by
    dsimp only [planarRotCLM]
    calc ‖Real.cos (-s) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + Real.sin (-s) • planarSymplecticJ‖
        ≤ ‖Real.cos (-s)‖ * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ +
            ‖Real.sin (-s)‖ * ‖planarSymplecticJ‖ := by
          simpa [norm_smul] using norm_add_le
            (Real.cos (-s) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (Real.sin (-s) • planarSymplecticJ)
      _ ≤ 1 * 1 + 1 * ‖planarSymplecticJ‖ := add_le_add
          (mul_le_mul (Real.abs_cos_le_one (-s)) ContinuousLinearMap.norm_id_le (norm_nonneg _)
            zero_le_one) (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (-s)) (norm_nonneg _))
      _ = 1 + ‖planarSymplecticJ‖ := by ring
  have hG'_bound : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ q ∈ closedBall ((0, 0) : ℝ × ℝ) r₁,
      ‖G' q s‖ ≤ B := fun s hs q hq ↦ by
    have h1 := ContinuousLinearMap.opNorm_comp_le (planarRotCLM (-s))
      ((fderiv ℝ Ψ (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
    have h2 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ Ψ (s, q))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans
      ((mul_le_mul (hrot_le s) (mul_le_mul_of_nonneg_right (hzM ⟨hs, hq⟩) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_nonneg zero_le_one (norm_nonneg _))).trans_eq (by dsimp [B]; ring))
  have hG0_eq : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), G' (0, 0) s = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    fun s hs ↦ ContinuousLinearMap.ext fun v ↦
      planarRotCLM_neg_fderiv_localFlow_zero h0 hY hDY hδ hΨ_an hΨ0 hΨt0 hΨ_ode
        ⟨by linarith [hs.1, Real.two_pi_pos], by linarith [hs.2, Real.two_pi_pos]⟩ v
  have hGq_cont : ∀ q ∈ closedBall ((0, 0) : ℝ × ℝ) r₁, ContinuousOn (G q) (Icc 0 (2 * Real.pi)) :=
    fun q hq s hs ↦
      (((analyticAt_planarRotCLM_neg (hΨ_an (s, q) (hK_sub s hs q hq))).continuousAt).comp_of_eq
        (continuous_id.prodMk continuous_const).continuousAt rfl).continuousWithinAt
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hG_meas : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), AEStronglyMeasurable (G q) μ₀ := by
    filter_upwards [closedBall_mem_nhds (0, 0) hr₁] with q hq
    exact ((hGq_cont q hq).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hG0_int : Integrable (G (0, 0)) μ₀ :=
    ((hGq_cont (0, 0) (mem_closedBall_self hr₁.le)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hG'0_meas : AEStronglyMeasurable (G' (0, 0)) μ₀ :=
    ((continuousOn_const.congr fun s hs ↦ hG0_eq s hs).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hB_int : Integrable (fun _ : ℝ ↦ B) μ₀ :=
    (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hbound : ∀ᵐ s ∂μ₀, ∀ q ∈ closedBall ((0, 0) : ℝ × ℝ) r₁, ‖G' q s‖ ≤ B :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun s hs q hq ↦
      hG'_bound s (Ioc_subset_Icc_self hs) q hq
  have hdiff : ∀ᵐ s ∂μ₀, ∀ q ∈ closedBall ((0, 0) : ℝ × ℝ) r₁, HasFDerivAt (G · s) (G' q s) q :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun s hs q hq ↦
      (planarRotCLM (-s)).hasFDerivAt.comp q
        (((hΨ_an (s, q) (hK_sub s (Ioc_subset_Icc_self hs) q hq)).differentiableAt.hasFDerivAt
          ).comp q (hasFDerivAt_prodMk_right s q))
  have hparam : HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), G q s)
      (∫ s in (0 : ℝ)..(2 * Real.pi), G' (0, 0) s) (0, 0) := by
    simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le] using
      hasFDerivAt_integral_of_dominated_of_fderiv_le
        (closedBall_mem_nhds (0, 0) hr₁) hG_meas hG0_int hG'0_meas hbound hB_int hdiff
  have hint_id : (∫ s in (0 : ℝ)..(2 * Real.pi), G' (0, 0) s) =
      (2 * Real.pi) • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      hG0_eq s (by rwa [uIcc_of_le Real.two_pi_pos.le] at hs)]; simp
  have hsmul : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), G q s)
      ((2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), G' (0, 0) s) (0, 0) :=
    hparam.const_smul (2 * Real.pi)⁻¹
  rw [hsmul.fderiv, hint_id, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

private lemma restrTargetEuclideanDisc {Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {r : ℝ}
    (hΘ : IsAnalyticDiffeomorph Θ) (h0_src : (0, 0) ∈ Θ.source) (hΘ0 : Θ (0, 0) = (0, 0))
    (hr : 0 < r) (hsub : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} ⊆ Θ.target) :
    let D : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2}
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      ⇑φ = ⇑Θ ∧ φ.source ⊆ Θ.source ∧ (0, 0) ∈ φ.source ∧ φ (0, 0) = (0, 0) ∧
      φ.target = D ∧ IsAnalyticDiffeomorph φ := by
  intro D
  have hD_open : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  let φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := (Θ.symm.restrOpen D hD_open).symm
  have hφ_tgt : φ.target = D := by
    change (Θ.symm.restrOpen D hD_open).source = D
    rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.mpr hsub
  have hφ_src : φ.source ⊆ Θ.source := fun q hq ↦ by
    have hmemD : φ q ∈ D := hφ_tgt ▸ φ.map_source hq
    rw [← φ.left_inv hq]; exact Θ.map_target (hsub hmemD)
  have h0_φsrc : ((0, 0) : ℝ × ℝ) ∈ φ.source := by
    have hsymm0 : φ.symm (0, 0) = (0, 0) :=
      (congrArg Θ.symm hΘ0.symm).trans (Θ.left_inv h0_src)
    rw [← hsymm0]; exact φ.map_target (hφ_tgt.symm ▸ by simp [D, sq_pos_of_pos hr])
  exact ⟨φ, rfl, hφ_src, h0_φsrc, hΘ0, hφ_tgt, (hΘ.symm.restrOpen D hD_open).symm⟩

/-- **Bochner $S^1$-averaging linearization of $2\pi$-periodic planar centers**: given an open
neighborhood `U₀` of `(0, 0)` and `Y : ℝ × ℝ → ℝ × ℝ` real-analytic on `U₀` with
`Y (0, 0) = (0, 0)`, `fderiv ℝ Y (0, 0) v = (v.2, -v.1)`, and every `q ∈ U₀ \ {(0, 0)}` lying on a
global $2\pi$-periodic integral curve of `Y` in `U₀`, there exist
`h₀ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)` and `r₀ > 0` mapping onto the Euclidean open disc
`{w | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2}` with `h₀.source ⊆ U₀`, `h₀ (0, 0) = (0, 0)`,
`IsAnalyticDiffeomorph h₀`, `fderiv ℝ h₀ (0, 0) = id`, and
`fderiv ℝ h₀ q (Y q) = ((h₀ q).2, -(h₀ q).1)` on `h₀.source`. -/
theorem exists_analyticDiffeomorph_bochner_linearization
    {Y : ℝ × ℝ → ℝ × ℝ} {U₀ : Set (ℝ × ℝ)}
    (hU₀ : IsOpen U₀) (h0 : (0, 0) ∈ U₀) (hY : AnalyticOnNhd ℝ Y U₀)
    (hY0 : Y (0, 0) = (0, 0))
    (hDY : ∀ v : ℝ × ℝ, fderiv ℝ Y (0, 0) v = (v.2, -v.1))
    (hper : ∀ q ∈ U₀, q ≠ (0, 0) →
      ∃ γ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn Y U₀ q γ ∧ Function.Periodic γ (2 * Real.pi)) :
    ∃ h₀ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), ∃ r₀ > 0,
      h₀.source ⊆ U₀ ∧ (0, 0) ∈ h₀.source ∧ h₀ (0, 0) = (0, 0) ∧
      h₀.target = {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2} ∧
      IsAnalyticDiffeomorph h₀ ∧
      fderiv ℝ h₀ (0, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
      ∀ q ∈ h₀.source, fderiv ℝ h₀ q (Y q) = ((h₀ q).2, -(h₀ q).1) := by
  obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hU₀ (0, 0) h0
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  obtain ⟨δ, hδ, hδ_le_U, Ψ, hΨ_an, _, hΨ0, hΨt0, hΨ_ode⟩ :=
    exists_analyticOnNhd_localFlow_zero_mapsTo (hY (0, 0) h0) hY0 h4pi hr_U
  have hball_δ_U : Metric.ball (0, 0) δ ⊆ U₀ := (ball_subset_ball hδ_le_U).trans hball_U
  let h : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), planarRotCLM (-s) (Ψ (s, q))
  have hh_an : AnalyticOnNhd ℝ h (Metric.ball (0, 0) δ) := analyticOnNhd_bochner_average hΨ_an
  have hh0 : h (0, 0) = (0, 0) := by
    dsimp only [h]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ((0, 0) : ℝ × ℝ)) fun s hs ↦ by
      rw [uIcc_of_le Real.two_pi_pos.le] at hs
      rw [hΨt0 s ⟨by linarith [hs.1, Real.two_pi_pos], by linarith [hs.2, Real.two_pi_pos]⟩]
      exact map_zero (planarRotCLM (-s))]
    simp
  have hDh0 : fderiv ℝ h (0, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    fderiv_bochner_average_zero h0 hY hDY hδ hΨ_an hΨ0 hΨt0 hΨ_ode
  have hh_conj : ∀ q ∈ Metric.ball (0, 0) δ, fderiv ℝ h q (Y q) = ((h q).2, -(h q).1) := by
    intro q hq
    obtain ⟨γ, hγ, hγ_per⟩ : ∃ γ : ℝ → ℝ × ℝ,
        IsPlanarIntegralCurveIn Y U₀ q γ ∧ Function.Periodic γ (2 * Real.pi) := by
      by_cases hq0 : q = (0, 0)
      · exact hq0 ▸ ⟨fun _ ↦ (0, 0),
          IsPlanarIntegralCurveIn.const_of_isPlanarSingularPt h0 (isPlanarSingularPt_iff.mpr hY0),
          fun _ ↦ rfl⟩
      · exact hper q (hball_δ_U hq) hq0
    have hΨ_eq_γ : ∀ t ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi), Ψ (t, q) = γ t :=
      localFlow_eq_integralCurve_on_Ioo (a := 4 * Real.pi) hY h4pi (hΨ0 q hq) (hΨ_ode q hq) hγ
    have h0_4pi : (0 : ℝ) ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi) :=
      ⟨by linarith [Real.two_pi_pos], h4pi⟩
    have hθ_ball : ∀ᶠ θ : ℝ in 𝓝 0,
        θ ∈ Ioo (-Real.pi) Real.pi ∧ Ψ (θ, q) ∈ Metric.ball (0, 0) δ := by
      have h1 : ∀ᶠ θ : ℝ in 𝓝 (0 : ℝ), θ ∈ Ioo (-Real.pi) Real.pi :=
        isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
      have h2 : ∀ᶠ θ : ℝ in 𝓝 (0 : ℝ), Ψ (θ, q) ∈ Metric.ball (0, 0) δ :=
        (hΨ_ode q hq 0 h0_4pi).continuousAt.preimage_mem_nhds
          (by rw [hΨ0 q hq]; exact isOpen_ball.mem_nhds hq)
      exact h1.and h2
    have hequiv : (fun θ : ℝ ↦ h (Ψ (θ, q))) =ᶠ[𝓝 0] fun θ : ℝ ↦ planarRotCLM θ (h q) := by
      filter_upwards [hθ_ball] with θ ⟨hθ, hΨθ_ball⟩
      have hγ_shift : IsPlanarIntegralCurveIn Y U₀ (Ψ (θ, q)) (fun t ↦ γ (t + θ)) := by
        rw [hΨ_eq_γ θ ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩]
        exact hγ.shift θ
      have hΨ_shift : ∀ s ∈ Ioo (-(4 * Real.pi)) (4 * Real.pi), Ψ (s, Ψ (θ, q)) = γ (s + θ) :=
        localFlow_eq_integralCurve_on_Ioo (a := 4 * Real.pi) hY h4pi (hΨ0 _ hΨθ_ball)
          (hΨ_ode _ hΨθ_ball) hγ_shift
      let φ : ℝ → ℝ × ℝ := fun u ↦ planarRotCLM (-u) (γ u)
      have hφ_cont : Continuous φ := by
        have hγc := hγ.continuous
        exact (((hγc.fst.mul (Real.continuous_cos.comp continuous_neg)).add
          (hγc.snd.mul (Real.continuous_sin.comp continuous_neg))).prodMk
          ((hγc.fst.neg.mul (Real.continuous_sin.comp continuous_neg)).add
          (hγc.snd.mul (Real.continuous_cos.comp continuous_neg)))).congr
          fun u ↦ (planarRotCLM_apply (-u) (γ u)).symm
      have hφ_per : Function.Periodic φ (2 * Real.pi) := fun u ↦ by
        dsimp only [φ]; rw [planarRotCLM_neg_add_two_pi, hγ_per u]
      have hstep1 : (∫ s in (0 : ℝ)..(2 * Real.pi), planarRotCLM (-s) (Ψ (s, Ψ (θ, q)))) =
          planarRotCLM θ (∫ s in (0 : ℝ)..(2 * Real.pi), φ (s + θ)) := by
        have hcongr : (∫ s in (0 : ℝ)..(2 * Real.pi), planarRotCLM (-s) (Ψ (s, Ψ (θ, q)))) =
            ∫ s in (0 : ℝ)..(2 * Real.pi), planarRotCLM θ (φ (s + θ)) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le Real.two_pi_pos.le] at hs
            rw [hΨ_shift s ⟨by linarith [hs.1, Real.two_pi_pos],
              by linarith [hs.2, Real.two_pi_pos]⟩]
            change _ = ((planarRotCLM θ).comp (planarRotCLM (-(s + θ)))) (γ (s + θ))
            rw [planarRotCLM_comp, show θ + -(s + θ) = -s by ring]
        have hint_φ : IntervalIntegrable (fun s : ℝ ↦ φ (s + θ)) volume 0 (2 * Real.pi) :=
          (hφ_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (2 * Real.pi)
        rw [hcongr]
        exact (planarRotCLM θ).intervalIntegral_comp_comm hint_φ
      have hstep2 : (∫ s in (0 : ℝ)..(2 * Real.pi), φ (s + θ)) =
          ∫ s in (0 : ℝ)..(2 * Real.pi), planarRotCLM (-s) (Ψ (s, q)) := by
        rw [intervalIntegral.integral_comp_add_right φ θ, zero_add, add_comm (2 * Real.pi) θ,
          Function.Periodic.intervalIntegral_add_eq hφ_per θ 0, zero_add]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le Real.two_pi_pos.le] at hs; dsimp only [φ]
        rw [hΨ_eq_γ s ⟨by linarith [hs.1, Real.two_pi_pos], by linarith [hs.2, Real.two_pi_pos]⟩]
      dsimp only [h]; rw [hstep1, hstep2, map_smul]
    have hd_lhs : HasDerivAt (fun θ : ℝ ↦ h (Ψ (θ, q))) (fderiv ℝ h q (Y q)) 0 := by
      have hh_d : HasFDerivAt h (fderiv ℝ h q) (Ψ (0, q)) := by
        rw [hΨ0 q hq]; exact (hh_an q hq).differentiableAt.hasFDerivAt
      have hΨ_d0 : HasDerivAt (fun s : ℝ ↦ Ψ (s, q)) (Y q) 0 := by
        simpa [hΨ0 q hq] using hΨ_ode q hq 0 h0_4pi
      simpa only [Function.comp_def] using hh_d.comp_hasDerivAt 0 hΨ_d0
    have hd_rhs : HasDerivAt (fun θ : ℝ ↦ planarRotCLM θ (h q)) ((h q).2, -(h q).1) 0 := by
      simpa [planarRotCLM_zero, planarSymplecticJ] using hasDerivAt_planarRotCLM_apply 0 (h q)
    exact (hd_lhs.congr_of_eventuallyEq hequiv.symm).unique hd_rhs
  obtain ⟨Θ, hΘ_coe, h0_Θsrc, hΘ_sub, hΘ_an, hΘ_symm_an⟩ :=
    (hh_an (0, 0) (mem_ball_self hδ)).exists_openPartialHomeomorph
      (L := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) (by rw [hDh0]; rfl) (ball_mem_nhds (0, 0) hδ)
  have hΘ0 : Θ (0, 0) = (0, 0) := by rw [hΘ_coe, hh0]
  obtain ⟨r₀, hr₀, hball_Θtgt⟩ :=
    Metric.isOpen_iff.mp Θ.open_target (0, 0) (hΘ0 ▸ Θ.map_source h0_Θsrc)
  have hD_sub : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2} ⊆ Θ.target := fun w hw ↦ hball_Θtgt <| by
    have hw_lt : w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 := hw
    have hw1 : |w.1| < r₀ := Real.sqrt_sq_eq_abs w.1 ▸ Real.sqrt_sq hr₀.le ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg w.2])
    have hw2 : |w.2| < r₀ := Real.sqrt_sq_eq_abs w.2 ▸ Real.sqrt_sq hr₀.le ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg w.1])
    exact mem_ball_zero_iff.mpr <| by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt hw1 hw2
  obtain ⟨h₀, hh₀_coe, hh₀_src_sub, h0_h₀src, hh₀0, hh₀_tgt, hh₀_diffeo⟩ :=
    restrTargetEuclideanDisc (isAnalyticDiffeomorph_iff.mpr ⟨hΘ_coe ▸ hΘ_an, hΘ_symm_an⟩)
      h0_Θsrc hΘ0 hr₀ hD_sub
  have hh₀_eq : ⇑h₀ = h := hh₀_coe.trans hΘ_coe
  exact ⟨h₀, r₀, hr₀, hh₀_src_sub.trans (hΘ_sub.trans hball_δ_U), h0_h₀src, hh₀0, hh₀_tgt,
    hh₀_diffeo, by rw [hh₀_eq, hDh0], fun q hq ↦ by
      rw [hh₀_eq]; exact hh_conj q (hΘ_sub (hh₀_src_sub hq))⟩

end BochnerCircleAveraging

/-! ### 3. Rotation-Invariant Real-Analytic Germ Extraction -/

section RotationInvariantGerm

private lemma exists_rot_eq_sqrt_zero (w : ℝ × ℝ) :
    ∃ θ : ℝ, (w.1 * Real.cos θ + w.2 * Real.sin θ, -w.1 * Real.sin θ + w.2 * Real.cos θ) =
      (Real.sqrt (w.1 ^ 2 + w.2 ^ 2), 0) := by
  by_cases hw : w = (0, 0)
  · exact hw ▸ ⟨0, by simp⟩
  · let z : ℂ := (w.1 : ℂ) + (w.2 : ℂ) * Complex.I
    have hz : z ≠ 0 := fun h ↦ hw <| Prod.ext
      (by simpa [z] using congrArg Complex.re h) (by simpa [z] using congrArg Complex.im h)
    have hnorm : ‖z‖ = Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := Complex.norm_add_mul_I w.1 w.2
    have hpos : 0 < Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := hnorm ▸ norm_pos_iff.mpr hz
    refine ⟨Complex.arg z, ?_⟩
    have hc : Real.cos (Complex.arg z) = w.1 / Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
      rw [Complex.cos_arg hz, hnorm]; simp [z]
    have hs : Real.sin (Complex.arg z) = w.2 / Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
      rw [Complex.sin_arg, hnorm]; simp [z]
    rw [hc, hs]; ext
    · dsimp only; field_simp [hpos.ne']
      linarith [Real.mul_self_sqrt (by positivity : 0 ≤ w.1 ^ 2 + w.2 ^ 2)]
    · dsimp only; field_simp [hpos.ne']; ring

/-- **Rotation-invariant real-analytic germ extraction**: if `Ω_ang : ℝ × ℝ → ℝ` is real-analytic
on the Euclidean open disc `{w | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2}` (`r₀ > 0`) and invariant under all
clockwise planar rotations, then there exist `f : ℝ → ℝ` and `δ₁ ∈ Ioo 0 r₀` such that `f` is
real-analytic on `Ioo (-δ₁ ^ 2) (δ₁ ^ 2)` (hence at `0`), `f 0 = Ω_ang (0, 0)`, and
`Ω_ang w = f (w.1 ^ 2 + w.2 ^ 2)` whenever `w.1 ^ 2 + w.2 ^ 2 < δ₁ ^ 2`. -/
theorem exists_analyticAt_sq_sum_of_rotation_invariant {Ω_ang : ℝ × ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hΩ_an : AnalyticOnNhd ℝ Ω_ang {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2})
    (hΩ_rot : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 → ∀ θ : ℝ,
      Ω_ang (w.1 * Real.cos θ + w.2 * Real.sin θ,
        -w.1 * Real.sin θ + w.2 * Real.cos θ) = Ω_ang w) :
    ∃ f : ℝ → ℝ, ∃ δ₁ ∈ Ioo 0 r₀,
      AnalyticOnNhd ℝ f (Ioo (-δ₁ ^ 2) (δ₁ ^ 2)) ∧ AnalyticAt ℝ f 0 ∧
      f 0 = Ω_ang (0, 0) ∧
      ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < δ₁ ^ 2 → Ω_ang w = f (w.1 ^ 2 + w.2 ^ 2) := by
  let g : ℝ → ℝ := fun ξ ↦ Ω_ang (ξ, 0)
  obtain ⟨p_raw, R, hp_raw⟩ : AnalyticAt ℝ g 0 :=
    (hΩ_an (0, 0) (by simpa using sq_pos_of_pos hr₀)).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  let c : ℕ → ℝ := fun n ↦ p_raw n (fun _ ↦ 1)
  have hp_eq : p_raw = FormalMultilinearSeries.ofScalars ℝ c := by
    refine FormalMultilinearSeries.ext fun n ↦ ContinuousMultilinearMap.ext fun v ↦ ?_
    conv_lhs => rw [show v = fun i ↦ v i • (1 : ℝ) by ext i; simp]
    rw [(p_raw n).map_smul_univ]
    simp [c, FormalMultilinearSeries.ofScalars, List.prod_ofFn, mul_comm]
  have hp : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) 0 R := hp_eq ▸ hp_raw
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let δ₁ : ℝ := min (ρ : ℝ) (r₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by exact_mod_cast hρ_pos) (half_pos hr₀)
  have hδ₁_lt_r₀ : δ₁ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  let r₁ : ℝ≥0 := ⟨δ₁, hδ₁_pos.le⟩
  have hr₁_le_ρ : r₁ ≤ ρ := by
    change (r₁ : ℝ) ≤ (ρ : ℝ); exact min_le_left (ρ : ℝ) (r₀ / 2)
  have hδ₁_nn_lt : (r₁ : ℝ≥0∞) < R := (ENNReal.coe_le_coe.mpr hr₁_le_ρ).trans_lt hρ_lt
  have hc_odd : ∀ k : ℕ, c (2 * k + 1) = 0 := by
    have hneg_ser : HasFPowerSeriesAt (fun ξ ↦ g (-ξ))
        (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (-1) ^ n * c n)) 0 := by
      rw [← FormalMultilinearSeries.ofScalars_comp_neg_id]
      exact (show HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ c)
        ((-ContinuousLinearMap.id ℝ ℝ) 0) by simpa using hp.hasFPowerSeriesAt
        ).compContinuousLinearMap (u := -ContinuousLinearMap.id ℝ ℝ)
    have hev : (fun ξ ↦ g (-ξ)) =ᶠ[𝓝 0] g := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hr₀] with ξ hξ
      have hsq : ξ ^ 2 + (0 : ℝ) ^ 2 < r₀ ^ 2 := by
        rw [zero_pow two_ne_zero, add_zero, sq_lt_sq, abs_of_pos hr₀]
        simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp hξ
      simpa [g] using hΩ_rot (ξ, 0) hsq Real.pi
    have hser_eq := (FormalMultilinearSeries.ofScalars_series_eq_iff ℝ
      (fun n ↦ (-1) ^ n * c n) c).mp
      (HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
        hneg_ser hp.hasFPowerSeriesAt hev)
    intro k; have hk := congrFun hser_eq (2 * k + 1)
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul] at hk; linarith
  let q_ser : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun k ↦ c (2 * k))
  let f : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (fun k ↦ c (2 * k))
  obtain ⟨C, -, hC⟩ := (FormalMultilinearSeries.ofScalars ℝ c).norm_mul_pow_le_of_lt_radius
    (hδ₁_nn_lt.trans_le hp.r_le)
  let r_sq : ℝ≥0 := ⟨δ₁ ^ 2, sq_nonneg δ₁⟩
  have hr_sq_le : (r_sq : ℝ≥0∞) ≤ q_ser.radius := q_ser.le_radius_of_bound C fun k ↦ by
    have hk := hC (2 * k); rw [FormalMultilinearSeries.ofScalars_norm] at hk ⊢
    have hpow : (r₁ : ℝ) ^ (2 * k) = (r_sq : ℝ) ^ k := by
      change δ₁ ^ (2 * k) = (δ₁ ^ 2) ^ k; rw [pow_mul]
    rwa [hpow] at hk
  have hr_sq_pos : (0 : ℝ≥0∞) < r_sq := by exact_mod_cast (sq_pos_of_pos hδ₁_pos : (0 : ℝ) < r_sq)
  have hf_ball : HasFPowerSeriesOnBall f q_ser 0 r_sq :=
    (q_ser.hasFPowerSeriesOnBall (hr_sq_pos.trans_le hr_sq_le)).mono hr_sq_pos hr_sq_le
  have hIoo_eq : Ioo (-δ₁ ^ 2) (δ₁ ^ 2) = Metric.eball (0 : ℝ) r_sq := by
    ext z
    rw [mem_Ioo, Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < (r_sq : ℝ) from sq_pos_of_pos hδ₁_pos)]
    exact abs_lt.symm
  have hf_an_Ioo : AnalyticOnNhd ℝ f (Ioo (-δ₁ ^ 2) (δ₁ ^ 2)) := hIoo_eq ▸ hf_ball.analyticOnNhd
  have hf0 : f 0 = Ω_ang (0, 0) := by
    have hs0 := hp.hasSum (Metric.mem_eball_self hp.r_pos)
    rw [zero_add] at hs0; have hc0 := hs0.tsum_eq
    rw [tsum_eq_single 0 fun n hn ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, zero_pow hn, smul_zero]] at hc0
    have hg0 : g 0 = c 0 := by simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hc0.symm
    simp [f, g, hg0]
  have hf_sq : ∀ ξ : ℝ, |ξ| < δ₁ → f (ξ ^ 2) = g ξ := fun ξ hξ ↦ by
    have hξ_ball : ξ ∈ Metric.eball (0 : ℝ) R := Metric.eball_subset_eball hδ₁_nn_lt.le <| by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < (r₁ : ℝ) from hδ₁_pos)]
      exact hξ
    have hξ2_ball : ξ ^ 2 ∈ Metric.eball (0 : ℝ) r_sq := by
      rw [← hIoo_eq, mem_Ioo]
      exact ⟨by nlinarith [sq_nonneg ξ, sq_pos_of_pos hδ₁_pos],
        by rw [sq_lt_sq, abs_of_pos hδ₁_pos]; exact hξ⟩
    have hsum_f := hf_ball.hasSum hξ2_ball
    have hsum_g := hp.hasSum hξ_ball
    simp only [zero_add, q_ser, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      at hsum_f hsum_g
    have hsum_g_even : HasSum (fun k : ℕ ↦ c (2 * k) * ξ ^ (2 * k)) (g ξ) := by
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
      refine (hinj.hasSum_iff (f := fun n ↦ c n * ξ ^ n) fun n hn ↦ ?_).mpr hsum_g
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact absurd ⟨k, rfl⟩ hn
      · rw [hc_odd k, zero_mul]
    exact (hsum_f.congr_fun fun k ↦ by rw [← pow_mul]).unique hsum_g_even
  refine ⟨f, δ₁, ⟨hδ₁_pos, hδ₁_lt_r₀⟩, hf_an_Ioo,
    hf_an_Ioo 0 ⟨by nlinarith [sq_pos_of_pos hδ₁_pos], sq_pos_of_pos hδ₁_pos⟩, hf0, fun w hw ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := exists_rot_eq_sqrt_zero w
  have hw_r₀ : w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 :=
    hw.trans (by rw [sq_lt_sq, abs_of_pos hδ₁_pos, abs_of_pos hr₀]; exact hδ₁_lt_r₀)
  have hsqrt_lt : |Real.sqrt (w.1 ^ 2 + w.2 ^ 2)| < δ₁ := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq hδ₁_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) hw
  calc Ω_ang w = g (Real.sqrt (w.1 ^ 2 + w.2 ^ 2)) := by rw [← hΩ_rot w hw_r₀ θ, hθ]
    _ = f (w.1 ^ 2 + w.2 ^ 2) := by rw [← hf_sq _ hsqrt_lt, Real.sq_sqrt (by positivity)]

end RotationInvariantGerm

/-! ### 4. Time-Rescaled Normal Form Assembly and Benchmark Witnesses -/

section ReturnTimeNormalFormAndWitnesses

/-- **Time-rescaled Poincaré–Lyapunov rotational normal form assembly**: if `X` is real-analytic
on an open neighborhood `U₀` of `(0, 0)` with `X (0, 0) = (0, 0)` and
`fderiv ℝ X (0, 0) q = (ω * q.2, -ω * q.1)` (`ω > 0`), and `T : ℝ × ℝ → ℝ` is a positive
`X`-invariant real-analytic return-time function on `U₀` with `T (0, 0) = 2 * Real.pi / ω` such
that every `q ∈ U₀ \ {(0, 0)}` lies on a `T q`-periodic integral curve of `X` in `U₀`, then
`(X, (0, 0))` is locally real-analytically conjugate to `(rotationalVectorField f, (0, 0))` for a
real-analytic profile `f` at `0` with `f 0 = ω`. -/
theorem exists_rotationalNormalForm_of_analytic_returnTime
    {X : ℝ × ℝ → ℝ × ℝ} {U₀ : Set (ℝ × ℝ)} {T : ℝ × ℝ → ℝ} {ω : ℝ}
    (hU₀ : IsOpen U₀) (h0 : (0, 0) ∈ U₀) (hX : AnalyticOnNhd ℝ X U₀)
    (hX0 : X (0, 0) = (0, 0)) (hω : 0 < ω)
    (hDX : ∀ q : ℝ × ℝ, fderiv ℝ X (0, 0) q = (ω * q.2, -ω * q.1))
    (hT_an : AnalyticOnNhd ℝ T U₀) (hT0 : T (0, 0) = 2 * Real.pi / ω)
    (hT_pos : ∀ q ∈ U₀, 0 < T q)
    (hT_inv : ∀ q ∈ U₀, fderiv ℝ T q (X q) = 0)
    (hper : ∀ q ∈ U₀, q ≠ (0, 0) →
      ∃ γ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X U₀ q γ ∧ Function.Periodic γ (T q)) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = ω ∧
      AreLocallyAnalyticallyConjugateAt X (rotationalVectorField f) (0, 0) (0, 0) := by
  let Y : ℝ × ℝ → ℝ × ℝ := fun q ↦ (T q / (2 * Real.pi)) • X q
  have hY_an : AnalyticOnNhd ℝ Y U₀ := fun q hq ↦
    ((hT_an q hq).div analyticAt_const Real.two_pi_pos.ne').smul (hX q hq)
  have hY0 : Y (0, 0) = (0, 0) := by dsimp [Y]; rw [hX0]; ext <;> simp
  have hDY : ∀ v : ℝ × ℝ, fderiv ℝ Y (0, 0) v = (v.2, -v.1) := fun v ↦ by
    have hd_scale := ((hT_an (0, 0) h0).div analyticAt_const Real.two_pi_pos.ne').differentiableAt
    have hv := DFunLike.congr_fun
      (hd_scale.hasFDerivAt.smul (hX (0, 0) h0).differentiableAt.hasFDerivAt).fderiv v
    change fderiv ℝ Y (0, 0) v = _ at hv; rw [hv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      show X (0, 0) = 0 from hX0, smul_zero, add_zero, hDX v]
    have hscale0 : (T / fun _ : ℝ × ℝ ↦ 2 * Real.pi) (0, 0) = ω⁻¹ := by
      change T (0, 0) / (2 * Real.pi) = ω⁻¹
      rw [hT0]; field_simp [hω.ne', Real.two_pi_pos.ne']
    rw [hscale0]
    ext
    · change ω⁻¹ * (ω * v.2) = v.2; rw [← mul_assoc, inv_mul_cancel₀ hω.ne', one_mul]
    · change ω⁻¹ * (-ω * v.1) = -v.1
      rw [neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ hω.ne', one_mul]
  have hY_per : ∀ q ∈ U₀, q ≠ (0, 0) →
      ∃ γ_tilde : ℝ → ℝ × ℝ,
        IsPlanarIntegralCurveIn Y U₀ q γ_tilde ∧ Function.Periodic γ_tilde (2 * Real.pi) := by
    intro q hq hqne
    obtain ⟨γ, hγ, hγ_per⟩ := hper q hq hqne
    rw [isPlanarIntegralCurveIn_iff] at hγ
    have hT_const : ∀ t : ℝ, T (γ t) = T q := fun t ↦ by
      have hd0 : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ T (γ τ)) 0 s := fun s ↦ by
        have hd := (hT_an (γ s) (hγ.2.1 s)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
          (hγ.2.2 s)
        rwa [hT_inv (γ s) (hγ.2.1 s)] at hd
      exact hγ.1 ▸ is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt)
        (fun s ↦ (hd0 s).deriv) t 0
    set c_q : ℝ := T q / (2 * Real.pi)
    refine ⟨fun s ↦ γ (c_q * s), isPlanarIntegralCurveIn_iff.mpr ⟨by simp [hγ.1],
      fun s ↦ hγ.2.1 (c_q * s), fun s ↦ ?_⟩, fun s ↦ ?_⟩
    · have hd := (hγ.2.2 (c_q * s)).scomp s (by simpa using (hasDerivAt_id' s).const_mul c_q)
      dsimp only [Y] at hd ⊢; rwa [hT_const (c_q * s)]
    · dsimp only; rw [show c_q * (s + 2 * Real.pi) = c_q * s + T q by
        dsimp [c_q]; field_simp [Real.two_pi_pos.ne'], hγ_per]
  obtain ⟨h₀, r₀, hr₀, hh₀_sub, h0_src, hh₀0, hh₀_tgt, hh₀_diffeo, _, hh₀_conj⟩ :=
    exists_analyticDiffeomorph_bochner_linearization hU₀ h0 hY_an hY0 hDY hY_per
  have hh₀_symm_an : AnalyticOnNhd ℝ h₀.symm h₀.target :=
    (isAnalyticDiffeomorph_iff.mp hh₀_diffeo).2
  let Ω_ang : ℝ × ℝ → ℝ := fun w ↦ 2 * Real.pi / T (h₀.symm w)
  have hΩ_an : AnalyticOnNhd ℝ Ω_ang {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2} := fun w hw ↦ by
    have hw_tgt : w ∈ h₀.target := hh₀_tgt ▸ hw
    have hsymm_U₀ : h₀.symm w ∈ U₀ := hh₀_sub (h₀.map_target hw_tgt)
    exact analyticAt_const.div ((hT_an _ hsymm_U₀).comp (hh₀_symm_an w hw_tgt))
      (hT_pos _ hsymm_U₀).ne'
  have hΩ_rot : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 → ∀ θ : ℝ,
      Ω_ang (w.1 * Real.cos θ + w.2 * Real.sin θ,
        -w.1 * Real.sin θ + w.2 * Real.cos θ) = Ω_ang w := fun w hw θ ↦ by
    have hrot_tgt : ∀ s : ℝ, planarRotCLM s w ∈ h₀.target := fun s ↦ by
      rw [hh₀_tgt]; change (planarRotCLM s w).1 ^ 2 + (planarRotCLM s w).2 ^ 2 < r₀ ^ 2
      rwa [planarRotCLM_sq_sum]
    let σ : ℝ → ℝ × ℝ := fun s ↦ h₀.symm (planarRotCLM s w)
    have hσ_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ T (σ τ)) 0 s := fun s ↦ by
      have hw_s := hrot_tgt s
      have hsymm_conj := hh₀_diffeo.fderiv_symm_conj (Y := fun z ↦ (z.2, -z.1)) hh₀_conj hw_s
      have hd_σ : HasDerivAt σ (Y (σ s)) s := by
        simpa [σ, Function.comp_def, planarSymplecticJ, hsymm_conj] using
          (hh₀_symm_an _ hw_s).differentiableAt.hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_planarRotCLM_apply s w)
      have hσ_U₀ : σ s ∈ U₀ := hh₀_sub (h₀.map_target hw_s)
      have hd_T := (hT_an (σ s) hσ_U₀).differentiableAt.hasFDerivAt.comp_hasDerivAt s hd_σ
      rwa [show fderiv ℝ T (σ s) (Y (σ s)) = 0 by
        dsimp [Y]; rw [map_smul, hT_inv (σ s) hσ_U₀, smul_zero]] at hd_T
    have hT_eq := is_const_of_deriv_eq_zero (fun s ↦ (hσ_deriv s).differentiableAt)
      (fun s ↦ (hσ_deriv s).deriv) θ 0
    have hσ0 : σ 0 = h₀.symm w := by dsimp [σ]; rw [planarRotCLM_zero]; rfl
    dsimp only [Ω_ang]; rw [← planarRotCLM_apply θ w]
    change 2 * Real.pi / T (σ θ) = 2 * Real.pi / T (h₀.symm w); rw [hT_eq, hσ0]
  obtain ⟨f, δ₁, ⟨hδ₁_pos, hδ₁_lt_r₀⟩, hf_an_Ioo, hf_an0, hf0_raw, hf_eq⟩ :=
    exists_analyticAt_sq_sum_of_rotation_invariant hr₀ hΩ_an hΩ_rot
  have hsymm0 : h₀.symm (0, 0) = (0, 0) :=
    (congrArg h₀.symm hh₀0.symm).trans (h₀.left_inv h0_src)
  have hf0 : f 0 = ω := by
    rw [hf0_raw]; dsimp only [Ω_ang]; rw [hsymm0, hT0]; field_simp [hω.ne', Real.two_pi_pos.ne']
  have hD₁_sub : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < δ₁ ^ 2} ⊆ h₀.target := by
    rw [hh₀_tgt]; intro w hw
    have hsq_lt : δ₁ ^ 2 < r₀ ^ 2 := by nlinarith [hδ₁_pos, hδ₁_lt_r₀]
    exact lt_trans hw hsq_lt
  obtain ⟨φ, hφ_coe, hφ_src_sub, h0_φsrc, hφ0, hφ_tgt, hφ_diffeo⟩ :=
    restrTargetEuclideanDisc hh₀_diffeo h0_src hh₀0 hδ₁_pos hD₁_sub
  have hXf_an : AnalyticOnNhd ℝ (rotationalVectorField f) φ.target := by
    rw [hφ_tgt]; exact (analyticOnNhd_rotationalVectorField hf_an_Ioo).mono fun w hw ↦
      ⟨by nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_pos_of_pos hδ₁_pos], hw⟩
  refine ⟨f, hf_an0, hf0, areLocallyAnalyticallyConjugateAt_iff.mpr
    ⟨φ, h0_φsrc, hφ0, hφ_diffeo, hX.mono (hφ_src_sub.trans hh₀_sub), hXf_an, fun r hr ↦ ?_⟩⟩
  have hr_h₀ : r ∈ h₀.source := hφ_src_sub hr
  have hr_U₀ : r ∈ U₀ := hh₀_sub hr_h₀
  have hφr_D₁ : (h₀ r).1 ^ 2 + (h₀ r).2 ^ 2 < δ₁ ^ 2 := by
    rw [← hφ_coe]; change φ r ∈ {w | w.1 ^ 2 + w.2 ^ 2 < δ₁ ^ 2}
    rw [← hφ_tgt]; exact φ.map_source hr
  have hXr_eq : X r = (2 * Real.pi / T r) • Y r := by
    dsimp only [Y]; rw [smul_smul,
      show 2 * Real.pi / T r * (T r / (2 * Real.pi)) = 1 by
        field_simp [(hT_pos r hr_U₀).ne', Real.two_pi_pos.ne'], one_smul]
  have hΩ_val : 2 * Real.pi / T r = f ((h₀ r).1 ^ 2 + (h₀ r).2 ^ 2) := by
    calc 2 * Real.pi / T r = Ω_ang (h₀ r) := by dsimp [Ω_ang]; rw [h₀.left_inv hr_h₀]
      _ = f ((h₀ r).1 ^ 2 + (h₀ r).2 ^ 2) := hf_eq (h₀ r) hφr_D₁
  rw [hφ_coe, hXr_eq, map_smul, hh₀_conj r hr_h₀, hΩ_val, rotationalVectorField_apply]
  ext <;> simp

/-- **Positive witness**: on any non-empty Euclidean open disc `{w | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2}`
(`r₀ > 0`), the rotation-invariant polynomial `w ↦ 1 + w.1 ^ 2 + w.2 ^ 2` extracts to a
real-analytic univariate profile `f` at `0` with `f 0 = 1` and `f z = 1 + z` on `Ioo 0 (δ₁ ^ 2)`.
-/
theorem exists_analyticAt_sq_sum_one_add {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ f : ℝ → ℝ, ∃ δ₁ ∈ Ioo 0 r₀,
      AnalyticOnNhd ℝ f (Ioo (-δ₁ ^ 2) (δ₁ ^ 2)) ∧ AnalyticAt ℝ f 0 ∧ f 0 = 1 ∧
      ∀ z ∈ Ioo 0 (δ₁ ^ 2), f z = 1 + z := by
  let Ω_ang : ℝ × ℝ → ℝ := fun w ↦ 1 + w.1 ^ 2 + w.2 ^ 2
  have hΩ_an : AnalyticOnNhd ℝ Ω_ang {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2} := fun _ _ ↦
    (analyticAt_const.add (analyticAt_fst.pow 2)).add (analyticAt_snd.pow 2)
  have hΩ_rot : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 → ∀ θ : ℝ,
      Ω_ang (w.1 * Real.cos θ + w.2 * Real.sin θ,
        -w.1 * Real.sin θ + w.2 * Real.cos θ) = Ω_ang w := fun w _ θ ↦ by
    dsimp only [Ω_ang]; linear_combination (w.1 ^ 2 + w.2 ^ 2) * Real.cos_sq_add_sin_sq θ
  obtain ⟨f, δ₁, hδ₁, hf_an_Ioo, hf_an0, hf0, hf_eq⟩ :=
    exists_analyticAt_sq_sum_of_rotation_invariant hr₀ hΩ_an hΩ_rot
  refine ⟨f, δ₁, hδ₁, hf_an_Ioo, hf_an0, by simpa [Ω_ang] using hf0, fun z hz ↦ ?_⟩
  have hsq : (Real.sqrt z) ^ 2 + (0 : ℝ) ^ 2 = z := by
    rw [zero_pow two_ne_zero, add_zero, Real.sq_sqrt hz.1.le]
  have hlt : (Real.sqrt z, (0 : ℝ)).1 ^ 2 + (Real.sqrt z, (0 : ℝ)).2 ^ 2 < δ₁ ^ 2 := by
    dsimp only; rw [hsq]; exact hz.2
  have heq := hf_eq (Real.sqrt z, 0) hlt
  rw [hsq] at heq; exact heq.symm.trans (by dsimp [Ω_ang]; linarith [hsq])

/-- **Sharpness witness**: the coordinate projection `(x, y) ↦ x` is not rotation-invariant on any
non-empty Euclidean open disc `{w | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2}` (`r₀ > 0`). -/
theorem not_rotation_invariant_fst_on_euclidean_disc {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ¬ ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 → ∀ θ : ℝ,
      (w.1 * Real.cos θ + w.2 * Real.sin θ) = w.1 := by
  intro hrot
  have hpi := hrot (r₀ / 2, 0) (by nlinarith) Real.pi
  simp only [Real.cos_pi, Real.sin_pi, mul_neg, mul_one, mul_zero, add_zero] at hpi
  linarith

end ReturnTimeNormalFormAndWitnesses

end Dynamics
