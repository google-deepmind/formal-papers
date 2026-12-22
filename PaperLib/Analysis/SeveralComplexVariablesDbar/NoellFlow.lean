module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Holomorphic Flows and Simultaneous Commuting Flow Integration

This file constructs local complex-analytic flows for holomorphic vector fields via Picard
iteration and integrates families of pairwise commuting holomorphic vector fields.

## Main declarations

* `Complex.exists_holomorphic_flow`: local complex-analytic flow of a holomorphic vector field via
  Picard iteration in `C(K, Fin d → ℂ)` and `TendstoUniformlyOn.differentiableOn`.
* `Complex.exists_commuting_flow_map`: simultaneous integration of pairwise commuting holomorphic
  vector fields `Y : Fin s → (Fin d → ℂ) → (Fin d → ℂ)`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped BigOperators ContDiff NNReal ENNReal

namespace Complex

open PaperLib.Analysis.Analytic

public section

/-! ### Part 1: Complex-analytic local flow via Picard iteration -/

/-- Restricting a `ℂ`-differentiable curve to the real axis preserves its derivative. -/
private lemma hasDerivAt_comp_ofReal {d : ℕ} {f : ℂ → (Fin d → ℂ)} {f' : Fin d → ℂ}
    {s : ℝ} (h : HasDerivAt f f' (s : ℂ)) :
    HasDerivAt (fun u : ℝ ↦ f (u : ℂ)) f' s := by
  simpa [Function.comp_def] using!
    (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasFDerivAt.hasDerivAt

/-- Auxiliary uniform norm, derivative, and Lipschitz bounds for a `ℂ`-analytic map on a closed
ball inside its domain. -/
private lemma exists_bound_lipschitz_of_analyticOnNhd {d : ℕ}
    {Y : (Fin d → ℂ) → (Fin d → ℂ)} {p₀ : Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hY : AnalyticOnNhd ℂ Y (ball p₀ R)) :
    ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧
      (∀ z ∈ closedBall p₀ (R / 2), ‖Y z‖ ≤ M) ∧
      (∀ z ∈ closedBall p₀ (R / 2), ‖fderiv ℂ Y z‖ ≤ L) ∧
      LipschitzOnWith L.toNNReal Y (closedBall p₀ (R / 2)) := by
  have hsub : closedBall p₀ (R / 2) ⊆ ball p₀ R := closedBall_subset_ball (by linarith)
  have hK : IsCompact (closedBall p₀ (R / 2)) := isCompact_closedBall p₀ (R / 2)
  have hne : (closedBall p₀ (R / 2)).Nonempty := nonempty_closedBall.mpr (by linarith)
  have hY_cont : ContinuousOn Y (closedBall p₀ (R / 2)) := (hY.continuousOn).mono hsub
  obtain ⟨zM, _, hzM⟩ := hK.exists_isMaxOn hne (continuous_norm.comp_continuousOn hY_cont)
  have hDY_cont : ContinuousOn (fderiv ℂ Y) (closedBall p₀ (R / 2)) := by
    have hsm : ContDiffOn ℂ 2 Y (ball p₀ R) :=
      (hY.differentiableOn.contDiffOn_of_finiteDimensional isOpen_ball)
    exact (hsm.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsub
  obtain ⟨zL, _, hzL⟩ := hK.exists_isMaxOn hne (continuous_norm.comp_continuousOn hDY_cont)
  refine ⟨‖Y zM‖, ‖fderiv ℂ Y zL‖, norm_nonneg _, norm_nonneg _,
    fun z hz ↦ hzM hz, fun z hz ↦ hzL hz, ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℂ) (fun z hz ↦
    (hY z (hsub hz)).differentiableAt) (fun z hz ↦ ?_)
    (convex_closedBall p₀ (R / 2))
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (norm_nonneg _)]
  exact hzL hz

/-- Parametric complex differentiability of the Picard integral
`q ↦ q.2 + ∫ s in 0..1, q.1 • Y (f ((s : ℂ) * q.1, q.2))`. -/
private lemma picard_integral_differentiableAt {d : ℕ}
    {Y : (Fin d → ℂ) → (Fin d → ℂ)} {p₀ : Fin d → ℂ} {R τ r M L : ℝ}
    (hR : 0 < R) (hτ : 0 < τ) (hL_nn : 0 ≤ L)
    (hY : AnalyticOnNhd ℂ Y (ball p₀ R))
    (hY_bd : ∀ z ∈ closedBall p₀ (R / 2), ‖Y z‖ ≤ M)
    (hDY_bd : ∀ z ∈ closedBall p₀ (R / 2), ‖fderiv ℂ Y z‖ ≤ L)
    {f : ℂ × (Fin d → ℂ) → (Fin d → ℂ)}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) τ ×ˢ ball p₀ r))
    (hf_maps : ∀ q ∈ ball (0 : ℂ) τ ×ˢ ball p₀ r, f q ∈ closedBall p₀ (R / 2))
    {q₀ : ℂ × (Fin d → ℂ)} (hq₀ : q₀ ∈ ball (0 : ℂ) τ ×ˢ ball p₀ r) :
    DifferentiableAt ℂ
      (fun q ↦ q.2 + ∫ s in (0 : ℝ)..1, q.1 • Y (f ((s : ℂ) * q.1, q.2))) q₀ := by
  let U : Set (ℂ × (Fin d → ℂ)) := ball (0 : ℂ) τ ×ˢ ball p₀ r
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have hY_cont : ContinuousOn Y (closedBall p₀ (R / 2)) :=
    hY.continuousOn.mono (closedBall_subset_ball (by linarith))
  obtain ⟨ht₀, hw₀⟩ := hq₀
  rw [mem_ball, dist_zero_right] at ht₀
  rw [mem_ball] at hw₀
  let δ : ℝ := min ((τ - ‖q₀.1‖) / 2) ((r - dist q₀.2 p₀) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let B : Set (ℂ × (Fin d → ℂ)) := ball q₀ δ
  have hB_sub : ∀ q ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ) * q.1, q.2) ∈ U ∧
      ball (((s : ℂ) * q.1, q.2)) (δ / 2) ⊆ U := by
    intro q hq s hs
    have hq1 : ‖q.1 - q₀.1‖ < δ :=
      (norm_fst_le (q - q₀)).trans_lt (by simpa [B, dist_eq_norm] using hq)
    have hq2 : dist q.2 q₀.2 < δ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq; exact hq.2
    have hnorm1 : ‖q.1‖ < ‖q₀.1‖ + δ := by
      calc ‖q.1‖ = ‖(q.1 - q₀.1) + q₀.1‖ := by abel_nf
        _ ≤ ‖q.1 - q₀.1‖ + ‖q₀.1‖ := norm_add_le _ _
        _ < δ + ‖q₀.1‖ := by linarith
        _ = ‖q₀.1‖ + δ := add_comm _ _
    have hdist2 : dist q.2 p₀ < dist q₀.2 p₀ + δ :=
      (dist_triangle q.2 q₀.2 p₀).trans_lt (by linarith)
    have hs1 : ‖(s : ℂ) * q.1‖ < ‖q₀.1‖ + δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      calc s * ‖q.1‖ ≤ 1 * ‖q.1‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖q.1‖ := one_mul _
        _ < ‖q₀.1‖ + δ := hnorm1
    have hδ1 : ‖q₀.1‖ + δ + δ / 2 < τ := by
      have : δ ≤ (τ - ‖q₀.1‖) / 2 := min_le_left _ _
      linarith
    have hδ2 : dist q₀.2 p₀ + δ + δ / 2 < r := by
      have : δ ≤ (r - dist q₀.2 p₀) / 2 := min_le_right _ _
      linarith
    refine ⟨⟨?_, ?_⟩, fun u hu ↦ ⟨?_, ?_⟩⟩
    · rw [mem_ball, dist_zero_right]; linarith
    · rw [mem_ball]; linarith
    · rw [mem_ball, dist_zero_right]
      have hu1 : ‖u.1 - (s : ℂ) * q.1‖ < δ / 2 :=
        (norm_fst_le (u - ((s : ℂ) * q.1, q.2))).trans_lt (by simpa [dist_eq_norm] using hu)
      calc ‖u.1‖ ≤ ‖u.1 - (s : ℂ) * q.1‖ + ‖(s : ℂ) * q.1‖ := by
            simpa [sub_add_cancel] using norm_add_le (u.1 - (s : ℂ) * q.1) ((s : ℂ) * q.1)
        _ < δ / 2 + (‖q₀.1‖ + δ) := add_lt_add hu1 hs1
        _ < τ := by linarith
    · rw [mem_ball]
      have hu2 : dist u.2 q.2 < δ / 2 := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hu; exact hu.2
      calc dist u.2 p₀ ≤ dist u.2 q.2 + dist q.2 p₀ := dist_triangle _ _ _
        _ < δ / 2 + (dist q₀.2 p₀ + δ) := add_lt_add hu2 hdist2
        _ < r := by linarith
  have hBU : B ⊆ U := fun q hq ↦ by
    have := (hB_sub q hq 1 ⟨zero_le_one, le_rfl⟩).1
    simpa using this
  let C_f : ℝ := ‖p₀‖ + R / 2
  have hf_bd : ∀ u ∈ U, ‖f u‖ ≤ C_f := fun u hu ↦ by
    have h := hf_maps u hu
    rw [mem_closedBall, dist_eq_norm] at h
    calc ‖f u‖ ≤ ‖f u - p₀‖ + ‖p₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (f u - p₀) p₀
      _ ≤ R / 2 + ‖p₀‖ := by linarith
      _ = C_f := add_comm _ _
  let scaleCLM (s : ℝ) : (ℂ × (Fin d → ℂ)) →L[ℂ] (ℂ × (Fin d → ℂ)) :=
    ((s : ℂ) • ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).prod
      (ContinuousLinearMap.snd ℂ ℂ (Fin d → ℂ))
  have hscaleCLM_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖scaleCLM s‖ ≤ 1 := by
    intro s hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, Prod.norm_def]
    refine max_le ?_ (norm_snd_le v)
    simp only [scaleCLM, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.1]
    calc s * ‖v.1‖ ≤ 1 * ‖v‖ :=
        mul_le_mul hs.2 (norm_fst_le v) (norm_nonneg _) zero_le_one
      _ = ‖v‖ := one_mul _
  let F : (ℂ × (Fin d → ℂ)) → ℝ → (Fin d → ℂ) :=
    fun q s ↦ q.1 • Y (f (scaleCLM s q))
  let F' : (ℂ × (Fin d → ℂ)) → ℝ →
      (ℂ × (Fin d → ℂ)) →L[ℂ] (Fin d → ℂ) :=
    fun q s ↦
      q.1 • ((fderiv ℂ Y (f (scaleCLM s q))).comp
        ((fderiv ℂ f (scaleCLM s q)).comp (scaleCLM s))) +
      (ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).smulRight (Y (f (scaleCLM s q)))
  have hF_diff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ B,
      HasFDerivAt (fun u ↦ F u s) (F' q s) q := by
    intro s hs q hq
    have hsu : scaleCLM s q ∈ U := (hB_sub q hq s hs).1
    have h1 : HasFDerivAt (fun u ↦ scaleCLM s u) (scaleCLM s) q := (scaleCLM s).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℂ f (scaleCLM s q)) (scaleCLM s q) :=
      (hf_diff.differentiableAt (hU_open.mem_nhds hsu)).hasFDerivAt
    have hYmem : f (scaleCLM s q) ∈ closedBall p₀ (R / 2) := hf_maps _ hsu
    have h3 : HasFDerivAt Y (fderiv ℂ Y (f (scaleCLM s q))) (f (scaleCLM s q)) :=
      (hY _ (closedBall_subset_ball (by linarith) hYmem)).differentiableAt.hasFDerivAt
    exact hasFDerivAt_fst.smul (h3.comp q (h2.comp q h1))
  let K_der : ℝ := τ * (L * (2 * C_f / (δ / 2))) + M
  have hF'_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ B, ‖F' q s‖ ≤ K_der := by
    intro s hs q hq
    have hsu := hB_sub q hq s hs
    have hYmem : f (scaleCLM s q) ∈ closedBall p₀ (R / 2) := hf_maps _ hsu.1
    have hDf : ‖fderiv ℂ f (scaleCLM s q)‖ ≤ 2 * C_f / (δ / 2) :=
      TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        (hf_diff.mono hsu.2) (half_pos hδ) fun u hu ↦ hf_bd u (hsu.2 hu)
    have hDY : ‖fderiv ℂ Y (f (scaleCLM s q))‖ ≤ L := hDY_bd _ hYmem
    have hq1 : ‖q.1‖ ≤ τ := by
      have : q ∈ U := hBU hq
      exact (by simpa [mem_ball, dist_zero_right] using this.1 : ‖q.1‖ < τ).le
    have hcomp_bd : ‖(fderiv ℂ Y (f (scaleCLM s q))).comp
        ((fderiv ℂ f (scaleCLM s q)).comp (scaleCLM s))‖ ≤
        L * (2 * C_f / (δ / 2)) := by
      calc ‖(fderiv ℂ Y (f (scaleCLM s q))).comp
            ((fderiv ℂ f (scaleCLM s q)).comp (scaleCLM s))‖
          ≤ ‖fderiv ℂ Y (f (scaleCLM s q))‖ *
            ‖(fderiv ℂ f (scaleCLM s q)).comp (scaleCLM s)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℂ Y (f (scaleCLM s q))‖ *
            (‖fderiv ℂ f (scaleCLM s q)‖ * ‖scaleCLM s‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _)
        _ ≤ L * ((2 * C_f / (δ / 2)) * 1) := by
              refine mul_le_mul hDY ?_ (by positivity) hL_nn
              exact mul_le_mul hDf (hscaleCLM_norm s hs) (norm_nonneg _)
                (div_nonneg (mul_nonneg zero_le_two (by dsimp only [C_f]; positivity))
                  (half_pos hδ).le)
        _ = L * (2 * C_f / (δ / 2)) := by ring
    have hfst_bd : ‖(ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).smulRight
        (Y (f (scaleCLM s q)))‖ ≤ M := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have hfst_op : ‖ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_fst_le v
      calc ‖ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)‖ * ‖Y (f (scaleCLM s q))‖
          ≤ 1 * M := mul_le_mul hfst_op (hY_bd _ hYmem) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    calc ‖F' q s‖
        ≤ ‖q.1‖ * ‖(fderiv ℂ Y (f (scaleCLM s q))).comp
            ((fderiv ℂ f (scaleCLM s q)).comp (scaleCLM s))‖ +
          ‖(ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).smulRight
            (Y (f (scaleCLM s q)))‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ τ * (L * (2 * C_f / (δ / 2))) + M :=
            add_le_add (mul_le_mul hq1 hcomp_bd (norm_nonneg _) hτ.le) hfst_bd
  have hF_cont : ∀ q ∈ B, ContinuousOn (F q) (Icc (0 : ℝ) 1) := by
    intro q hq
    have hsc_cont : ContinuousOn (fun s : ℝ ↦ scaleCLM s q) (Icc 0 1) :=
      ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn
    have hcomp_cont : ContinuousOn (fun s : ℝ ↦ f (scaleCLM s q)) (Icc 0 1) :=
      hf_diff.continuousOn.comp hsc_cont fun s hs ↦ (hB_sub q hq s hs).1
    have hY_comp : ContinuousOn (fun s : ℝ ↦ Y (f (scaleCLM s q))) (Icc 0 1) :=
      hY_cont.comp hcomp_cont fun s hs ↦ hf_maps _ (hB_sub q hq s hs).1
    dsimp only [F]
    exact (continuousOn_const (c := q.1)).smul hY_comp
  have hF'_cont : ContinuousOn (F' q₀) (Icc (0 : ℝ) 1) := by
    have hsc_cont : Continuous (fun s : ℝ ↦ scaleCLM s q₀) :=
      (Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const
    have hscL_eq : (fun s : ℝ ↦ scaleCLM s) = fun s : ℝ ↦
        (s : ℂ) • ((ContinuousLinearMap.inl ℂ ℂ (Fin d → ℂ)).comp
          (ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ))) +
        (ContinuousLinearMap.inr ℂ ℂ (Fin d → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (Fin d → ℂ)) := by
      funext s
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_ <;> simp [scaleCLM]
    have hscL_cont : Continuous (fun s : ℝ ↦ scaleCLM s) := by
      rw [hscL_eq]
      exact (Complex.continuous_ofReal.smul continuous_const).add continuous_const
    have hDf_cont : ContinuousOn (fderiv ℂ f) U :=
      (hf_diff.contDiffOn_of_finiteDimensional hU_open (n := 2)).continuousOn_fderiv_of_isOpen
        hU_open (by norm_num)
    have hDY_cont : ContinuousOn (fderiv ℂ Y) (ball p₀ R) :=
      (hY.differentiableOn.contDiffOn_of_finiteDimensional isOpen_ball (n := 2)
        ).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
    have hf_cont : ContinuousOn (fun s : ℝ ↦ f (scaleCLM s q₀)) (Icc 0 1) :=
      hf_diff.continuousOn.comp hsc_cont.continuousOn fun s hs ↦
        (hB_sub q₀ (mem_ball_self hδ) s hs).1
    have hY_arg : MapsTo (fun s : ℝ ↦ f (scaleCLM s q₀)) (Icc 0 1) (ball p₀ R) :=
      fun s hs ↦
        closedBall_subset_ball (by linarith) (hf_maps _ (hB_sub q₀ (mem_ball_self hδ) s hs).1)
    have hA : ContinuousOn (fun s : ℝ ↦ fderiv ℂ Y (f (scaleCLM s q₀))) (Icc 0 1) :=
      hDY_cont.comp hf_cont hY_arg
    have hB : ContinuousOn (fun s : ℝ ↦ fderiv ℂ f (scaleCLM s q₀)) (Icc 0 1) :=
      hDf_cont.comp hsc_cont.continuousOn fun s hs ↦ (hB_sub q₀ (mem_ball_self hδ) s hs).1
    have hterm1 : ContinuousOn (fun s : ℝ ↦
        (fderiv ℂ Y (f (scaleCLM s q₀))).comp
          ((fderiv ℂ f (scaleCLM s q₀)).comp (scaleCLM s))) (Icc 0 1) :=
      hA.clm_comp (hB.clm_comp hscL_cont.continuousOn)
    have hYcomp : ContinuousOn (fun s : ℝ ↦ Y (f (scaleCLM s q₀))) (Icc 0 1) :=
      hY.continuousOn.comp hf_cont hY_arg
    have hterm2 : ContinuousOn (fun s : ℝ ↦
        (ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).smulRight
          (Y (f (scaleCLM s q₀)))) (Icc 0 1) :=
      (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ℂ × (Fin d → ℂ)) (Fin d → ℂ)
        (ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ))).continuous.comp_continuousOn hYcomp
    dsimp only [F']
    exact ((continuousOn_const (c := q₀.1)).smul hterm1).add hterm2
  have hderiv_int : HasFDerivAt (fun q ↦ ∫ s in (0 : ℝ)..1, F q s)
      (∫ s in (0 : ℝ)..1, F' q₀ s) q₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := B) (bound := fun _ ↦ K_der) (ball_mem_nhds q₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [ball_mem_nhds q₀ hδ] with q hq
      exact ((hF_cont q hq).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
        ).aestronglyMeasurable measurableSet_uIoc
    · exact (hF_cont q₀ (mem_ball_self hδ)).intervalIntegrable_of_Icc zero_le_one
    · exact (hF'_cont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
        ).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun s hs q hq ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hF'_bd s (Ioc_subset_Icc_self hs) q hq
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s hs q hq ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hF_diff s (Ioc_subset_Icc_self hs) q hq
  exact differentiableAt_snd.add hderiv_int.differentiableAt

/-- Local complex-analytic flow of a holomorphic vector field `Y` on `ball p₀ R`:
produces radii `τ > 0` and `r > 0` and a map `Φ : ℂ → (Fin d → ℂ) → (Fin d → ℂ)`
jointly `ℂ`-analytic on `ball 0 τ ×ˢ ball p₀ r`, with `Φ 0 w = w`,
`HasDerivAt (fun z ↦ Φ z w) (Y (Φ t w)) t`, mapping into `ball p₀ (R / 2)`, and
preserving real points whenever `p₀` and `Y` are real. -/
theorem exists_holomorphic_flow {d : ℕ}
    {Y : (Fin d → ℂ) → (Fin d → ℂ)} {p₀ : Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hY : AnalyticOnNhd ℂ Y (ball p₀ R)) :
    ∃ (τ r : ℝ) (Φ : ℂ → (Fin d → ℂ) → (Fin d → ℂ)),
      0 < τ ∧ 0 < r ∧ r ≤ R / 4 ∧
      AnalyticOnNhd ℂ (Function.uncurry Φ) (ball (0 : ℂ) τ ×ˢ ball p₀ r) ∧
      (∀ w ∈ ball p₀ r, Φ 0 w = w) ∧
      (∀ t ∈ ball (0 : ℂ) τ, ∀ w ∈ ball p₀ r,
        Φ t w ∈ ball p₀ (R / 2) ∧ HasDerivAt (fun z ↦ Φ z w) (Y (Φ t w)) t) ∧
      (∀ (x₀ : Fin d → ℝ), p₀ = ofRealPi x₀ →
        (∀ x ∈ ball x₀ R, ∀ i, (Y (ofRealPi x) i).im = 0) →
        ∀ t : ℝ, |t| < τ → ∀ x ∈ ball x₀ r, ∀ i,
          (Φ (t : ℂ) (ofRealPi x) i).im = 0) := by
  classical
  obtain ⟨M, L, hM_nn, hL_nn, hY_bd, hDY_bd, hY_lip⟩ :=
    exists_bound_lipschitz_of_analyticOnNhd hR hY
  let r : ℝ := R / 4
  have hr : 0 < r := by dsimp only [r]; linarith
  let τ : ℝ := min (r / (M + 1)) (1 / (2 * (L + 1)))
  have hτ : 0 < τ := lt_min (div_pos hr (by linarith)) (by positivity)
  have hτM : τ * M ≤ r := by
    calc τ * M ≤ (r / (M + 1)) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM_nn
      _ ≤ (r / (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = r := div_mul_cancel₀ r (by linarith)
  have hτL : τ * L ≤ 1 / 2 := by
    calc τ * L ≤ (1 / (2 * (L + 1))) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL_nn
      _ ≤ (1 / (2 * (L + 1))) * (L + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  let K : Set (ℂ × (Fin d → ℂ)) := closedBall (0 : ℂ) τ ×ˢ closedBall p₀ r
  let U : Set (ℂ × (Fin d → ℂ)) := ball (0 : ℂ) τ ×ˢ ball p₀ r
  have hK_cpct : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpct
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have hUK : U ⊆ K := Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  let extFun : C(K, Fin d → ℂ) → (ℂ × (Fin d → ℂ) → (Fin d → ℂ)) :=
    fun φ q ↦ if hq : q ∈ K then φ ⟨q, hq⟩ else 0
  let S : Set C(K, Fin d → ℂ) :=
    {φ | (∀ p : K, ‖φ p - p.val.2‖ ≤ r) ∧ DifferentiableOn ℂ (extFun φ) U}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u φ hu hlim
    refine ⟨fun p ↦ ?_, ?_⟩
    · have hpt : Tendsto (fun n ↦ ‖u n p - p.val.2‖) atTop (𝓝 ‖φ p - p.val.2‖) :=
        ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at p).sub
          tendsto_const_nhds |>.norm
      exact le_of_tendsto hpt (Eventually.of_forall fun n ↦ (hu n).1 p)
    · have hunif : TendstoUniformlyOn (fun n ↦ extFun (u n)) (extFun φ) atTop U := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have hdist : ∀ᶠ n in atTop, dist (u n) φ < ε :=
          Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim ε hε)
        filter_upwards [hdist] with n hn q hq
        have hqK : q ∈ K := hUK hq
        simp only [extFun, hqK, ↓reduceDIte]
        have hle := ContinuousMap.dist_apply_le_dist (f := u n) (g := φ) (⟨q, hqK⟩ : K)
        rw [dist_comm]
        exact hle.trans_lt hn
      exact hunif.differentiableOn (Eventually.of_forall fun n ↦ (hu n).2) hU_open
  have hS_maps : ∀ φ ∈ S, ∀ p : K, φ p ∈ closedBall p₀ (R / 2) := by
    intro φ hφ p
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖φ p - p.val.2‖ ≤ r := hφ.1 p
    have h2 : ‖p.val.2 - p₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using p.property.2
    calc ‖φ p - p₀‖ = ‖(φ p - p.val.2) + (p.val.2 - p₀)‖ := by abel_nf
      _ ≤ ‖φ p - p.val.2‖ + ‖p.val.2 - p₀‖ := norm_add_le _ _
      _ ≤ r + r := add_le_add h1 h2
      _ = R / 2 := by dsimp only [r]; ring
  have hscaleK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : K, ((s : ℂ) * p.val.1, p.val.2) ∈ K := by
    intro s hs p
    refine ⟨?_, p.property.2⟩
    simp only [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.1]
    have ht : ‖p.val.1‖ ≤ τ := by simpa [mem_closedBall, dist_zero_right] using p.property.1
    calc s * ‖p.val.1‖ ≤ 1 * τ := mul_le_mul hs.2 ht (norm_nonneg _) zero_le_one
      _ = τ := one_mul τ
  have hG_mem : ∀ (p : K) (s : ℝ),
      (((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2) ∈ K := fun p s ↦
    hscaleK (max 0 (min 1 s)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ p
  let picardRaw (φ : C(K, Fin d → ℂ)) (p : K) : Fin d → ℂ :=
    p.val.2 + ∫ s in (0 : ℝ)..1, p.val.1 •
      Y (φ ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩)
  have hY_cont : ContinuousOn Y (closedBall p₀ (R / 2)) :=
    hY.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hpicard_cont : ∀ φ ∈ S, Continuous (picardRaw φ) := by
    intro φ hφ
    refine (continuous_snd.comp continuous_subtypeVal).add ?_
    let G' : K → ℝ → (Fin d → ℂ) := fun p s ↦
      p.val.1 • Y (φ ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩)
    have hG'_cont : Continuous (Function.uncurry G') := by
      have harg : Continuous (fun q : K × ℝ ↦
          (⟨(((max 0 (min 1 q.2) : ℝ) : ℂ) * q.1.val.1, q.1.val.2), hG_mem q.1 q.2⟩ : K)) := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prodMk ?_
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))
        refine Continuous.mul ?_
          (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))
        exact Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_snd))
      exact (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).smul
        (hY_cont.comp_continuous (φ.continuous.comp harg) fun q ↦ hS_maps φ hφ _)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG'_cont 0 1
  have hpicard_mem : ∀ (φ : C(K, Fin d → ℂ)) (hφ : φ ∈ S),
      (⟨picardRaw φ, hpicard_cont φ hφ⟩ : C(K, Fin d → ℂ)) ∈ S := by
    intro φ hφ
    refine ⟨fun p ↦ ?_, fun q₀ hq₀ ↦ ?_⟩
    · dsimp only [ContinuousMap.coe_mk, picardRaw]
      rw [add_sub_cancel_left]
      have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖p.val.1 • Y (φ ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2),
            hG_mem p s⟩)‖ ≤ τ * M := by
        intro s _
        rw [norm_smul]
        have ht : ‖p.val.1‖ ≤ τ := by simpa [mem_closedBall, dist_zero_right] using p.property.1
        exact mul_le_mul ht (hY_bd _ (hS_maps φ hφ _)) (norm_nonneg _) hτ.le
      calc ‖∫ s in (0 : ℝ)..1, _‖
          ≤ (τ * M) * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = τ * M := by norm_num
        _ ≤ r := hτM
    · have hdiff_q₀ := picard_integral_differentiableAt hR hτ hL_nn hY hY_bd hDY_bd
        hφ.2 (fun q hq ↦ by
          have hqK : q ∈ K := hUK hq
          simp only [extFun, hqK, ↓reduceDIte]
          exact hS_maps φ hφ ⟨q, hqK⟩) hq₀
      have heveq : extFun ⟨picardRaw φ, hpicard_cont φ hφ⟩ =ᶠ[𝓝 q₀]
          fun q ↦ q.2 + ∫ s in (0 : ℝ)..1, q.1 • Y (extFun φ ((s : ℂ) * q.1, q.2)) := by
        filter_upwards [hU_open.mem_nhds hq₀] with q hq
        have hqK : q ∈ K := hUK hq
        simp only [extFun, hqK, ↓reduceDIte, ContinuousMap.coe_mk, picardRaw]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hclamp : max 0 (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
        have hsuK : ((s : ℂ) * q.1, q.2) ∈ K := hscaleK s hs ⟨q, hqK⟩
        simp only [hsuK, ↓reduceDIte, hclamp]
      exact (hdiff_q₀.congr_of_eventuallyEq heveq).differentiableWithinAt
  -- Contraction mapping on the complete nonempty subtype `↥S`.
  have : CompleteSpace ↥S := hS_closed.completeSpace_coe
  have hS_ne : Nonempty ↥S := by
    let φ₀ : C(K, Fin d → ℂ) :=
      ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtypeVal⟩
    refine ⟨⟨φ₀, fun p ↦ by simp [φ₀, hr.le], ?_⟩⟩
    intro q₀ hq₀
    have hev : extFun φ₀ =ᶠ[𝓝 q₀] Prod.snd := by
      filter_upwards [hU_open.mem_nhds hq₀] with q hq
      have hqK : q ∈ K := hUK hq
      simp only [extFun, hqK, ↓reduceDIte, φ₀, ContinuousMap.coe_mk]
    exact (differentiableAt_snd.congr_of_eventuallyEq hev).differentiableWithinAt
  let T : ↥S → ↥S :=
    fun φ ↦ ⟨⟨picardRaw φ.val, hpicard_cont φ.val φ.property⟩, hpicard_mem φ.val φ.property⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
    change dist (⟨picardRaw φ₁.val, hpicard_cont φ₁.val φ₁.property⟩ : C(K, Fin d → ℂ))
        ⟨picardRaw φ₂.val, hpicard_cont φ₂.val φ₂.property⟩ ≤
        ((1 / 2 : ℝ≥0) : ℝ) * dist φ₁.val φ₂.val
    rw [ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)]
    intro p
    simp only [ContinuousMap.coe_mk, picardRaw]
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    have hint : ∀ φ ∈ S, IntervalIntegrable
        (fun s : ℝ ↦ p.val.1 •
          Y (φ ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩))
        volume 0 1 := by
      intro φ hφ
      have harg : Continuous (fun s : ℝ ↦
          (⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩ : K)) := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prodMk ?_ continuous_const
        exact (Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_id))).mul continuous_const
      have hcY : Continuous (fun s : ℝ ↦
          Y (φ ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩)) :=
        hY_cont.comp_continuous (φ.continuous.comp harg) fun s ↦ hS_maps φ hφ _
      exact (hcY.const_smul p.val.1).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub (hint φ₁.val φ₁.property) (hint φ₂.val φ₂.property)]
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖p.val.1 • Y (φ₁.val ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2),
            hG_mem p s⟩) -
          p.val.1 • Y (φ₂.val ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2),
            hG_mem p s⟩)‖ ≤
          τ * (L * dist φ₁.val φ₂.val) := by
      intro s _
      rw [← smul_sub, norm_smul]
      have ht : ‖p.val.1‖ ≤ τ := by simpa [mem_closedBall, dist_zero_right] using p.property.1
      let ps : K := ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩
      have hlip := hY_lip.dist_le_mul (φ₁.val ps) (hS_maps φ₁.val φ₁.property ps)
        (φ₂.val ps) (hS_maps φ₂.val φ₂.property ps)
      rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm] at hlip
      have hd := ContinuousMap.dist_apply_le_dist (f := φ₁.val) (g := φ₂.val) ps
      have hYdiff : ‖Y (φ₁.val ps) - Y (φ₂.val ps)‖ ≤ L * dist φ₁.val φ₂.val :=
        hlip.trans (mul_le_mul_of_nonneg_left hd hL_nn)
      exact mul_le_mul ht hYdiff (norm_nonneg _) hτ.le
    calc ‖∫ s in (0 : ℝ)..1, _‖
        ≤ (τ * (L * dist φ₁.val φ₂.val)) * |1 - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = (τ * L) * dist φ₁.val φ₂.val := by norm_num; ring
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist φ₁.val φ₂.val :=
          mul_le_mul_of_nonneg_right (by simpa using hτL) dist_nonneg
  let φ_fix : ↥S := hT_contr.fixedPoint T
  have hfix : T φ_fix = φ_fix := hT_contr.fixedPoint_isFixedPt
  let Φ : ℂ → (Fin d → ℂ) → (Fin d → ℂ) := fun t w ↦ extFun φ_fix.val (t, w)
  have hΦ_an : AnalyticOnNhd ℂ (Function.uncurry Φ) U := by
    have hfun : Function.uncurry Φ = extFun φ_fix.val := by ext ⟨t, w⟩ i; rfl
    rw [hfun]
    exact φ_fix.property.2.analyticOnNhd_of_finiteDimensional hU_open
  have hΦ_eq : ∀ p : K, Φ p.val.1 p.val.2 = picardRaw φ_fix.val p := by
    intro p
    have h1 : (T φ_fix).val p = φ_fix.val p := congrArg (fun x : ↥S ↦ x.val p) hfix
    have h2 : Φ p.val.1 p.val.2 = φ_fix.val p := by simp [Φ, extFun, p.property]
    rw [h2, ← h1]
    rfl
  have hΦ_zero : ∀ w ∈ ball p₀ r, Φ 0 w = w := by
    intro w hw
    have hp : ((0 : ℂ), w) ∈ K := hUK ⟨mem_ball_self hτ, hw⟩
    rw [hΦ_eq ⟨(0, w), hp⟩]
    simp [picardRaw]
  have hΦ_mem : ∀ t ∈ ball (0 : ℂ) τ, ∀ w ∈ ball p₀ r,
      Φ t w ∈ ball p₀ (R / 2) := by
    intro t ht w hw
    have hp : (t, w) ∈ K := hUK ⟨ht, hw⟩
    have h1 : ‖Φ t w - w‖ ≤ r := by simpa [Φ, extFun, hp] using φ_fix.property.1 ⟨(t, w), hp⟩
    have h2 : dist w p₀ < r := mem_ball.mp hw
    rw [mem_ball]
    calc dist (Φ t w) p₀ ≤ dist (Φ t w) w + dist w p₀ := dist_triangle _ _ _
      _ = ‖Φ t w - w‖ + dist w p₀ := by rw [dist_eq_norm]
      _ < r + r := by linarith
      _ = R / 2 := by dsimp only [r]; ring
  have hΦ_deriv : ∀ t ∈ ball (0 : ℂ) τ, ∀ w ∈ ball p₀ r,
      HasDerivAt (fun z ↦ Φ z w) (Y (Φ t w)) t := by
    intro t₀ ht₀ w hw
    let g : ℂ → (Fin d → ℂ) := fun z ↦ Φ z w
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) τ) := fun z hz ↦
      AnalyticAt.comp (g := Function.uncurry Φ) (f := fun u : ℂ ↦ (u, w))
        (hΦ_an (z, w) ⟨hz, hw⟩) (analyticAt_id.prod analyticAt_const)
    have hdg_an : AnalyticOnNhd ℂ (deriv g) (ball (0 : ℂ) τ) := by
      intro z hz
      have hfd : AnalyticAt ℂ (fderiv ℂ g) z := (hg_an z hz).fderiv
      have heval : deriv g = fun u ↦ fderiv ℂ g u 1 := rfl
      rw [heval]
      exact (ContinuousLinearMap.apply ℂ (Fin d → ℂ) (1 : ℂ)).analyticAt _ |>.comp hfd
    have hYg_an : AnalyticOnNhd ℂ (fun z ↦ Y (g z)) (ball (0 : ℂ) τ) := fun z hz ↦
      AnalyticAt.comp (g := Y) (f := g)
        (hY _ (ball_subset_ball (by linarith) (hΦ_mem z hz w hw))) (hg_an z hz)
    have hdiff_an : AnalyticOnNhd ℂ (fun z ↦ deriv g z - Y (g z)) (ball (0 : ℂ) τ) :=
      hdg_an.sub hYg_an
    -- On real `s ∈ (-τ, τ)`, `g s = w + ∫ u in 0..s, Y (g u)` so `deriv g s = Y (g s)`.
    have hreal_eq : ∀ s : ℝ, |s| < τ →
        g (s : ℂ) = w + ∫ u in (0 : ℝ)..s, Y (g (u : ℂ)) := by
      intro s hs
      have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) τ := by
        simpa [mem_ball, dist_zero_right] using hs
      have hp : ((s : ℂ), w) ∈ K := hUK ⟨hs_ball, hw⟩
      dsimp only [g]
      rw [hΦ_eq ⟨((s : ℂ), w), hp⟩]
      dsimp only [picardRaw]
      congr 1
      have hcongr : ∫ u in (0 : ℝ)..1,
          (s : ℂ) • Y (φ_fix.val ⟨(((max 0 (min 1 u) : ℝ) : ℂ) * (s : ℂ), w),
            hG_mem ⟨((s : ℂ), w), hp⟩ u⟩) =
          ∫ u in (0 : ℝ)..1, s • Y (g (((u * s : ℝ) : ℂ))) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hclamp : max 0 (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
        have huK : ((u : ℂ) * (s : ℂ), w) ∈ K := hscaleK u hu ⟨((s : ℂ), w), hp⟩
        simp only [g, Φ, extFun, Complex.ofReal_mul, huK, ↓reduceDIte, hclamp, Complex.coe_smul]
      rw [hcongr, intervalIntegral.integral_smul,
        intervalIntegral.smul_integral_comp_mul_right (f := fun u : ℝ ↦ Y (g (u : ℂ))) s]
      simp only [one_mul, zero_mul]
      rfl
    have hreal_zero : ∀ s : ℝ, |s| < τ → deriv g (s : ℂ) - Y (g (s : ℂ)) = 0 := by
      intro s hs
      have hcont_Y : ContinuousOn (fun u : ℝ ↦ Y (g (u : ℂ))) (Ioo (-τ) τ) := by
        refine hY.continuousOn.comp ?_ fun u hu ↦ ?_
        · exact hg_an.continuousOn.comp Complex.continuous_ofReal.continuousOn fun u hu ↦ by
            rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            exact hu
        · refine ball_subset_ball (by linarith) (hΦ_mem (u : ℂ) ?_ w hw)
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact hu
      have hs_Ioo : s ∈ Ioo (-τ) τ := abs_lt.mp hs
      have hint : IntervalIntegrable (fun u : ℝ ↦ Y (g (u : ℂ))) volume 0 s := by
        refine (hcont_Y.mono ?_).intervalIntegrable
        intro u hu
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
      have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ Y (g (u : ℂ))) (𝓝 s) :=
        hcont_Y.stronglyMeasurableAtFilter isOpen_Ioo s hs_Ioo
      have hca : ContinuousAt (fun u : ℝ ↦ Y (g (u : ℂ))) s :=
        hcont_Y.continuousAt (isOpen_Ioo.mem_nhds hs_Ioo)
      have hD1 : HasDerivAt (fun u : ℝ ↦ w + ∫ x in (0 : ℝ)..u, Y (g (x : ℂ)))
          (Y (g (s : ℂ))) s := by
        simpa using! (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_add w
      have hev : (fun u : ℝ ↦ g (u : ℂ)) =ᶠ[𝓝 s]
          (fun u : ℝ ↦ w + ∫ x in (0 : ℝ)..u, Y (g (x : ℂ))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_Ioo] with u hu
        exact hreal_eq u (abs_lt.mpr hu)
      have hD2 : HasDerivAt (fun u : ℝ ↦ g (u : ℂ)) (Y (g (s : ℂ))) s :=
        hD1.congr_of_eventuallyEq hev
      have hD3 : HasDerivAt (fun u : ℝ ↦ g (u : ℂ)) (deriv g (s : ℂ)) s := by
        have hdg : HasDerivAt g (deriv g (s : ℂ)) (s : ℂ) :=
          (hg_an (s : ℂ) (by simpa [mem_ball, dist_zero_right] using hs)
            ).differentiableAt.hasDerivAt
        exact hasDerivAt_comp_ofReal hdg
      rw [hD3.unique hD2, sub_self]
    -- Extend `deriv g z - Y (g z) = 0` from `(-τ, τ)` to `ball 0 τ`.
    let h1 : (Fin 1 → ℂ) → (Fin d → ℂ) := fun z ↦ deriv g (z 0) - Y (g (z 0))
    have hh1_an : AnalyticOnNhd ℂ h1 (ball (ofRealPi (0 : Fin 1 → ℝ)) τ) := by
      intro z hz
      have hz0 : z 0 ∈ ball (0 : ℂ) τ := by
        have := (dist_pi_lt_iff hτ).mp (mem_ball.mp hz) 0
        simpa using this
      let eval0 : (Fin 1 → ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
      exact AnalyticAt.comp (g := fun u ↦ deriv g u - Y (g u)) (f := eval0)
        (hdiff_an (z 0) hz0) (eval0.analyticAt z)
    have hh1_real : ∀ x ∈ ball (0 : Fin 1 → ℝ) τ, h1 (ofRealPi x) = 0 := by
      intro x hx
      have hx0 : |x 0| < τ := by
        have := (dist_pi_lt_iff hτ).mp (mem_ball.mp hx) 0
        simpa [dist_zero_right, Real.norm_eq_abs] using this
      simp only [h1, ofRealPi_apply]
      exact hreal_zero (x 0) hx0
    have hzero : deriv g t₀ - Y (g t₀) = 0 := by
      have ht_mem : (fun _ : Fin 1 ↦ t₀) ∈ ball (ofRealPi (0 : Fin 1 → ℝ)) τ := by
        rw [mem_ball, dist_pi_lt_iff hτ]
        intro _; simpa using mem_ball.mp ht₀
      exact analyticOnNhd_eqOn_zero_of_realSlice hτ hh1_an hh1_real (fun _ ↦ t₀) ht_mem
    have hdg : HasDerivAt g (deriv g t₀) t₀ := (hg_an t₀ ht₀).differentiableAt.hasDerivAt
    rwa [sub_eq_zero.mp hzero] at hdg
  -- Reality preservation via conjugation symmetry and uniqueness of the Picard fixed point.
  refine ⟨τ, r, Φ, hτ, hr, le_rfl, hΦ_an, hΦ_zero,
    fun t ht w hw ↦ ⟨hΦ_mem t ht w hw, hΦ_deriv t ht w hw⟩, ?_⟩
  intro x₀ hp₀ hY_real t ht x hx
  subst hp₀
  have hstar_pi_norm : ∀ z : Fin d → ℂ, ‖star z‖ = ‖z‖ := fun z ↦ by
    simp only [Pi.norm_def, Pi.star_apply, nnNorm_star]
  have hstar_ofRealPi : ∀ y : Fin d → ℝ, star (ofRealPi y) = ofRealPi y := fun y ↦ by
    ext i; simp
  have hstar_ballR : ∀ z : Fin d → ℂ,
      z ∈ ball (ofRealPi x₀) R → star z ∈ ball (ofRealPi x₀) R := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [← hstar_ofRealPi x₀, ← star_sub, hstar_pi_norm]
    exact hz
  have hY_conj : ∀ z ∈ ball (ofRealPi x₀) R, star (Y (star z)) = Y z := by
    let D : (Fin d → ℂ) → (Fin d → ℂ) := fun z ↦ star (Y (star z)) - Y z
    have hD_an : AnalyticOnNhd ℂ D (ball (ofRealPi x₀) R) := fun z hz ↦
      ((star_star z ▸ (hY _ (hstar_ballR z hz)).star_star :
        AnalyticAt ℂ (fun u ↦ star (Y (star u))) z)).sub (hY z hz)
    have hD_real : ∀ y ∈ ball x₀ R, D (ofRealPi y) = 0 := by
      intro y hy
      dsimp only [D]
      rw [hstar_ofRealPi, sub_eq_zero]
      ext i
      exact Complex.conj_eq_iff_im.mpr (hY_real y hy i)
    intro z hz
    exact sub_eq_zero.mp (analyticOnNhd_eqOn_zero_of_realSlice hR hD_an hD_real z hz)
  have hstarK : ∀ p : ℂ × (Fin d → ℂ), p ∈ K → star p ∈ K := by
    intro p hp
    refine ⟨?_, ?_⟩
    · simpa [mem_closedBall, dist_zero_right, Prod.fst_star, norm_star] using hp.1
    · rw [mem_closedBall, dist_eq_norm, Prod.snd_star, ← hstar_ofRealPi x₀, ← star_sub,
        hstar_pi_norm]
      simpa [mem_closedBall, dist_eq_norm] using hp.2
  have hstarU : ∀ p : ℂ × (Fin d → ℂ), p ∈ U → star p ∈ U := by
    intro p hp
    refine ⟨?_, ?_⟩
    · simpa [mem_ball, dist_zero_right, Prod.fst_star, norm_star] using hp.1
    · rw [mem_ball, dist_eq_norm, Prod.snd_star, ← hstar_ofRealPi x₀, ← star_sub,
        hstar_pi_norm]
      simpa [mem_ball, dist_eq_norm] using hp.2
  let φ_conj : C(K, Fin d → ℂ) :=
    ⟨fun p ↦ star (φ_fix.val ⟨star p.val, hstarK p.val p.property⟩),
      continuous_star.comp (φ_fix.val.continuous.comp
        ((continuous_star.comp continuous_subtypeVal).subtype_mk _))⟩
  have hφ_conj_S : φ_conj ∈ S := by
    refine ⟨fun p ↦ ?_, fun q hq ↦ ?_⟩
    · dsimp only [φ_conj, ContinuousMap.coe_mk]
      have h1 : star (φ_fix.val ⟨star p.val, hstarK p.val p.property⟩) - p.val.2 =
          star (φ_fix.val ⟨star p.val, hstarK p.val p.property⟩ - (star p.val).2) := by
        rw [star_sub, Prod.snd_star, star_star]
      rw [h1, hstar_pi_norm]
      exact φ_fix.property.1 ⟨star p.val, hstarK p.val p.property⟩
    · have hd : DifferentiableAt ℂ (fun u ↦ star (extFun φ_fix.val (star u))) q :=
        star_star q ▸ (φ_fix.property.2.differentiableAt
          (hU_open.mem_nhds (hstarU q hq))).star_star
      have hev : extFun φ_conj =ᶠ[𝓝 q] fun u ↦ star (extFun φ_fix.val (star u)) := by
        filter_upwards [hU_open.mem_nhds hq] with u hu
        have huK : u ∈ K := hUK hu
        have hsuK : star u ∈ K := hstarK u huK
        simp only [extFun, huK, hsuK, ↓reduceDIte, φ_conj, ContinuousMap.coe_mk]
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hconj_fix : T ⟨φ_conj, hφ_conj_S⟩ = ⟨φ_conj, hφ_conj_S⟩ := by
    apply Subtype.ext
    ext p i
    change (picardRaw φ_conj p) i = (star (φ_fix.val ⟨star p.val, hstarK p.val p.property⟩)) i
    have hfix_star := congrArg (fun x : ↥S ↦ x.val ⟨star p.val, hstarK p.val p.property⟩) hfix
    change picardRaw φ_fix.val ⟨star p.val, hstarK p.val p.property⟩ =
        φ_fix.val ⟨star p.val, hstarK p.val p.property⟩ at hfix_star
    rw [← hfix_star]
    dsimp only [picardRaw]
    have hproj : ∀ (f : ℝ → Fin d → ℂ), IntervalIntegrable f volume 0 1 →
        (∫ s in (0 : ℝ)..1, f s) i = ∫ s in (0 : ℝ)..1, f s i := fun f hf ↦ by
      simpa using (ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hf |>.symm
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ p.val.1 •
        Y (φ_conj ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2),
          hG_mem p s⟩)) volume 0 1 := by
      have harg : Continuous (fun s : ℝ ↦
          (⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩ : K)) := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prodMk ?_ continuous_const
        exact (Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_id))).mul continuous_const
      have hc1 : Continuous (fun s : ℝ ↦
          Y (φ_conj ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2), hG_mem p s⟩)) :=
        hY_cont.comp_continuous (φ_conj.continuous.comp harg) fun s ↦ hS_maps _ hφ_conj_S _
      exact (hc1.const_smul p.val.1).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (star p.val).1 •
        Y (φ_fix.val ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2),
          hG_mem ⟨star p.val, hstarK p.val p.property⟩ s⟩)) volume 0 1 := by
      have harg : Continuous (fun s : ℝ ↦
          (⟨(((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2),
            hG_mem ⟨star p.val, hstarK p.val p.property⟩ s⟩ : K)) := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prodMk ?_ continuous_const
        exact (Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_id))).mul continuous_const
      have hc2 : Continuous (fun s : ℝ ↦
          Y (φ_fix.val ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2),
            hG_mem ⟨star p.val, hstarK p.val p.property⟩ s⟩)) :=
        hY_cont.comp_continuous (φ_fix.val.continuous.comp harg) fun s ↦ hS_maps _ φ_fix.property _
      exact (hc2.const_smul (star p.val).1).intervalIntegrable 0 1
    have hsnd_eq : star ((star p.val).2 i) = p.val.2 i := by simp
    rw [Pi.add_apply, Pi.star_apply, Pi.add_apply, star_add, hsnd_eq,
      hproj _ hint1, hproj _ hint2]
    congr 1
    rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← Complex.star_def]
    have hpt_eq : star ((((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2)) =
        (((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2) := by
      ext <;> simp [mul_comm]
    have hmem_ball : φ_fix.val ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2),
        hG_mem ⟨star p.val, hstarK p.val p.property⟩ s⟩ ∈ ball (ofRealPi x₀) R :=
      closedBall_subset_ball (by linarith) (hS_maps _ φ_fix.property _)
    have hYeq : Y (star (φ_fix.val ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2),
        hG_mem ⟨star p.val, hstarK p.val p.property⟩ s⟩)) =
        star (Y (φ_fix.val ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2),
          hG_mem ⟨star p.val, hstarK p.val p.property⟩ s⟩)) := by
      have h := hY_conj _ hmem_ball
      simpa using congrArg star h
    simp only [φ_conj, ContinuousMap.coe_mk, Pi.smul_apply, smul_eq_mul, Prod.fst_star,
      star_mul', star_star]
    rw [show (⟨star ((((max 0 (min 1 s) : ℝ) : ℂ) * p.val.1, p.val.2)),
        hstarK _ (hG_mem p s)⟩ : K) =
        ⟨(((max 0 (min 1 s) : ℝ) : ℂ) * (star p.val).1, (star p.val).2),
          hG_mem ⟨star p.val, hstarK p.val p.property⟩ s⟩ from Subtype.ext hpt_eq]
    rw [hYeq, Pi.star_apply]
    simp only [Prod.fst_star]
  have huniq : (⟨φ_conj, hφ_conj_S⟩ : ↥S) = φ_fix := hT_contr.fixedPoint_unique hconj_fix
  intro i
  have htx : ((t : ℂ), ofRealPi x) ∈ K := by
    refine hUK ⟨?_, ?_⟩
    · simpa [mem_ball, dist_zero_right] using ht
    · simpa [mem_ball, dist_ofRealPi] using hx
  have hst : star ((t : ℂ), ofRealPi x) = ((t : ℂ), ofRealPi x) := by
    ext <;> simp
  have heq := congrArg (fun u : ↥S ↦ u.val ⟨((t : ℂ), ofRealPi x), htx⟩ i) huniq
  dsimp only [φ_conj, ContinuousMap.coe_mk, Pi.star_apply] at heq
  rw [show (⟨star ((t : ℂ), ofRealPi x), hstarK _ htx⟩ : K) =
      ⟨((t : ℂ), ofRealPi x), htx⟩ from Subtype.ext hst] at heq
  have hΦeq : Φ (t : ℂ) (ofRealPi x) i = φ_fix.val ⟨((t : ℂ), ofRealPi x), htx⟩ i := by
    simp [Φ, extFun, htx]
  rw [hΦeq]
  exact Complex.conj_eq_iff_im.mp heq

/-! ### Part 4: Simultaneous integration of commuting holomorphic vector fields -/

/-- If `[Y₁, Y₂] = 0` on `ball p₀ R`, then the flow `Φ₁` of `Y₁` preserves `Y₂`:
`fderiv ℂ (Φ₁ t) w (Y₂ w) = Y₂ (Φ₁ t w)` for all `(t, w)` in the flow domain. -/
private lemma flow_fderiv_commuting_field {d : ℕ}
    {Y₁ Y₂ : (Fin d → ℂ) → (Fin d → ℂ)} {p₀ : Fin d → ℂ} {R τ r : ℝ}
    (hR : 0 < R) (hτ : 0 < τ) (hr : 0 < r) (hrR : r ≤ R / 4)
    (hY₁ : AnalyticOnNhd ℂ Y₁ (ball p₀ R)) (hY₂ : AnalyticOnNhd ℂ Y₂ (ball p₀ R))
    (hcomm : ∀ z ∈ ball p₀ R, VectorField.lieBracket ℂ Y₁ Y₂ z = 0)
    {Φ₁ : ℂ → (Fin d → ℂ) → (Fin d → ℂ)}
    (hΦ₁_an : AnalyticOnNhd ℂ (Function.uncurry Φ₁) (ball (0 : ℂ) τ ×ˢ ball p₀ r))
    (hΦ₁_zero : ∀ w ∈ ball p₀ r, Φ₁ 0 w = w)
    (hΦ₁_ode : ∀ t ∈ ball (0 : ℂ) τ, ∀ w ∈ ball p₀ r,
      Φ₁ t w ∈ ball p₀ (R / 2) ∧ HasDerivAt (fun z ↦ Φ₁ z w) (Y₁ (Φ₁ t w)) t) :
    ∀ t ∈ ball (0 : ℂ) τ, ∀ w ∈ ball p₀ r,
      fderiv ℂ (Φ₁ t) w (Y₂ w) = Y₂ (Φ₁ t w) := by
  obtain ⟨_, L₁, _, hL₁_nn, _, hDY₁_bd, _⟩ :=
    exists_bound_lipschitz_of_analyticOnNhd hR hY₁
  intro t₀ ht₀ w hw
  let U : Set (ℂ × (Fin d → ℂ)) := ball (0 : ℂ) τ ×ˢ ball p₀ r
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have hΦ₁_sm : ContDiffOn ℂ 2 (Function.uncurry Φ₁) U :=
    hΦ₁_an.differentiableOn.contDiffOn_of_finiteDimensional hU_open
  let A : ℂ → (Fin d → ℂ) :=
    fun z ↦ fderiv ℂ (Function.uncurry Φ₁) (z, w) (0, Y₂ w)
  let B : ℂ → (Fin d → ℂ) := fun z ↦ Y₂ (Φ₁ z w)
  have hA_eq : ∀ z ∈ ball (0 : ℂ) τ, fderiv ℂ (Φ₁ z) w (Y₂ w) = A z := by
    intro z hz
    have hcomp : Φ₁ z = (Function.uncurry Φ₁) ∘ (fun u ↦ (z, u)) := rfl
    have h1 : HasFDerivAt (fun u ↦ (z, u)) (ContinuousLinearMap.inr ℂ ℂ (Fin d → ℂ)) w :=
      (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
    have h2 : HasFDerivAt (Function.uncurry Φ₁)
        (fderiv ℂ (Function.uncurry Φ₁) (z, w)) (z, w) :=
      (hΦ₁_an (z, w) ⟨hz, hw⟩).differentiableAt.hasFDerivAt
    rw [hcomp, (h2.comp w h1).fderiv]
    rfl
  rw [hA_eq t₀ ht₀]
  have hA_an : AnalyticOnNhd ℂ A (ball (0 : ℂ) τ) := by
    intro z hz
    have hfd : AnalyticAt ℂ (fderiv ℂ (Function.uncurry Φ₁)) (z, w) :=
      (hΦ₁_an (z, w) ⟨hz, hw⟩).fderiv
    have hfd' : AnalyticAt ℂ (fun u : ℂ ↦ fderiv ℂ (Function.uncurry Φ₁) (u, w)) z :=
      AnalyticAt.comp (g := fderiv ℂ (Function.uncurry Φ₁)) (f := fun u : ℂ ↦ (u, w))
        hfd (analyticAt_id.prod analyticAt_const)
    exact ((ContinuousLinearMap.apply ℂ (Fin d → ℂ)
      ((0 : ℂ), Y₂ w)).analyticAt _).comp hfd'
  have hB_an : AnalyticOnNhd ℂ B (ball (0 : ℂ) τ) := fun z hz ↦
    AnalyticAt.comp (g := Y₂) (f := fun u : ℂ ↦ Φ₁ u w)
      (hY₂ _ (ball_subset_ball (by linarith) (hΦ₁_ode z hz w hw).1))
      (AnalyticAt.comp (g := Function.uncurry Φ₁) (f := fun u : ℂ ↦ (u, w))
        (hΦ₁_an (z, w) ⟨hz, hw⟩) (analyticAt_id.prod analyticAt_const))
  -- Show `A (s : ℂ) = B (s : ℂ)` on `s ∈ (-τ, τ)` via linear ODE uniqueness.
  have hA_deriv : ∀ s ∈ Ioo (-τ) τ,
      HasDerivAt (fun u : ℝ ↦ A (u : ℂ))
        (fderiv ℂ Y₁ (Φ₁ (s : ℂ) w) (A (s : ℂ))) s := by
    intro s hs
    have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) τ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
    have hsymm : IsSymmSndFDerivAt ℂ (Function.uncurry Φ₁) ((s : ℂ), w) :=
      (hΦ₁_sm.contDiffAt (hU_open.mem_nhds ⟨hs_ball, hw⟩)).isSymmSndFDerivAt (by norm_num)
    have hfd2 : HasFDerivAt (fderiv ℂ (Function.uncurry Φ₁))
        (fderiv ℂ (fderiv ℂ (Function.uncurry Φ₁)) ((s : ℂ), w)) ((s : ℂ), w) :=
      (hΦ₁_an ((s : ℂ), w) ⟨hs_ball, hw⟩).fderiv.differentiableAt.hasFDerivAt
    have hA_cderiv : HasDerivAt A
        (fderiv ℂ (fderiv ℂ (Function.uncurry Φ₁))
          ((s : ℂ), w) (1, 0) (0, Y₂ w)) (s : ℂ) := by
      have hline : HasDerivAt (fun z : ℂ ↦ (z, w)) ((1 : ℂ), (0 : Fin d → ℂ)) (s : ℂ) :=
        (hasDerivAt_id (s : ℂ)).prodMk (hasDerivAt_const (s : ℂ) w)
      have heval : HasFDerivAt (fun q : ℂ × (Fin d → ℂ) ↦
          fderiv ℂ (Function.uncurry Φ₁) q (0, Y₂ w))
          ((ContinuousLinearMap.apply ℂ (Fin d → ℂ) ((0 : ℂ), Y₂ w)).comp
            (fderiv ℂ (fderiv ℂ (Function.uncurry Φ₁)) ((s : ℂ), w))) ((s : ℂ), w) :=
        (ContinuousLinearMap.apply ℂ (Fin d → ℂ) ((0 : ℂ), Y₂ w)).hasFDerivAt.comp _ hfd2
      exact heval.comp_hasDerivAt (s : ℂ) hline
    have hsymm_eq : fderiv ℂ (fderiv ℂ (Function.uncurry Φ₁))
          ((s : ℂ), w) (1, 0) (0, Y₂ w) =
        fderiv ℂ (fderiv ℂ (Function.uncurry Φ₁)) ((s : ℂ), w) (0, Y₂ w) (1, 0) :=
      hsymm.eq (1, 0) (0, Y₂ w)
    -- Compute `fderiv (fun q ↦ fderiv Φ₁ q (1, 0)) (s, w) (0, Y₂ w)` via `DY₁`.
    have hD1_eq : (fun q : ℂ × (Fin d → ℂ) ↦ fderiv ℂ (Function.uncurry Φ₁) q (1, 0))
        =ᶠ[𝓝 ((s : ℂ), w)]
        (fun q : ℂ × (Fin d → ℂ) ↦ Y₁ (Function.uncurry Φ₁ q)) := by
      filter_upwards [hU_open.mem_nhds ⟨hs_ball, hw⟩] with q hq
      have hline : HasDerivAt (fun z : ℂ ↦ (z, q.2)) ((1 : ℂ), (0 : Fin d → ℂ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      have hcomp := (hΦ₁_an q hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1 hline
      exact hcomp.unique (hΦ₁_ode q.1 hq.1 q.2 hq.2).2
    have hLHS : HasFDerivAt
        (fun q : ℂ × (Fin d → ℂ) ↦ fderiv ℂ (Function.uncurry Φ₁) q (1, 0))
        ((ContinuousLinearMap.apply ℂ (Fin d → ℂ) ((1 : ℂ), (0 : Fin d → ℂ))).comp
          (fderiv ℂ (fderiv ℂ (Function.uncurry Φ₁)) ((s : ℂ), w))) ((s : ℂ), w) :=
      (ContinuousLinearMap.apply ℂ (Fin d → ℂ)
        ((1 : ℂ), (0 : Fin d → ℂ))).hasFDerivAt.comp _ hfd2
    have hRHS : HasFDerivAt (fun q : ℂ × (Fin d → ℂ) ↦ Y₁ (Function.uncurry Φ₁ q))
        ((fderiv ℂ Y₁ (Φ₁ (s : ℂ) w)).comp
          (fderiv ℂ (Function.uncurry Φ₁) ((s : ℂ), w))) ((s : ℂ), w) :=
      (hY₁ _ (ball_subset_ball (by linarith) (hΦ₁_ode (s : ℂ) hs_ball w hw).1)
        ).differentiableAt.hasFDerivAt.comp ((s : ℂ), w)
        (hΦ₁_an ((s : ℂ), w) ⟨hs_ball, hw⟩).differentiableAt.hasFDerivAt
    have hval := congrArg (fun L ↦ L ((0 : ℂ), Y₂ w))
      ((hLHS.congr_of_eventuallyEq hD1_eq.symm).unique hRHS)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hval
    rw [hsymm_eq, hval] at hA_cderiv
    exact hasDerivAt_comp_ofReal hA_cderiv
  have hB_deriv : ∀ s ∈ Ioo (-τ) τ,
      HasDerivAt (fun u : ℝ ↦ B (u : ℂ))
        (fderiv ℂ Y₁ (Φ₁ (s : ℂ) w) (B (s : ℂ))) s := by
    intro s hs
    have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) τ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
    have hmem : Φ₁ (s : ℂ) w ∈ ball p₀ R :=
      ball_subset_ball (by linarith) (hΦ₁_ode (s : ℂ) hs_ball w hw).1
    have h1 : HasDerivAt B
        (fderiv ℂ Y₂ (Φ₁ (s : ℂ) w) (Y₁ (Φ₁ (s : ℂ) w))) (s : ℂ) :=
      (hY₂ _ hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt (s : ℂ)
        (hΦ₁_ode (s : ℂ) hs_ball w hw).2
    have hlie := hcomm _ hmem
    rw [VectorField.lieBracket_eq, sub_eq_zero] at hlie
    rw [hlie] at h1
    exact hasDerivAt_comp_ofReal h1
  have h0_eq : A (0 : ℂ) = B (0 : ℂ) := by
    rw [← hA_eq 0 (mem_ball_self hτ)]
    have hΦ0 : Φ₁ 0 =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact hΦ₁_zero u hu
    have hf0 : fderiv ℂ (Φ₁ 0) w = ContinuousLinearMap.id ℂ (Fin d → ℂ) :=
      (hasFDerivAt_id w).congr_of_eventuallyEq hΦ0 |>.fderiv
    rw [hf0]
    simp [B, hΦ₁_zero w hw]
  have hreal_eq :
      EqOn (fun u : ℝ ↦ A (u : ℂ)) (fun u : ℝ ↦ B (u : ℂ)) (Ioo (-τ) τ) := by
    refine ODE_solution_unique_of_mem_Ioo
      (v := fun (s : ℝ) (x : Fin d → ℂ) ↦ fderiv ℂ Y₁ (Φ₁ (s : ℂ) w) x)
      (s := fun _ ↦ univ) (K := L₁.toNNReal) (t₀ := 0) ?_ ⟨by linarith, hτ⟩ ?_ ?_ h0_eq
    · intro s hs
      have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) τ := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
      have hbd : ‖fderiv ℂ Y₁ (Φ₁ (s : ℂ) w)‖ ≤ L₁ :=
        hDY₁_bd _ (ball_subset_closedBall (hΦ₁_ode (s : ℂ) hs_ball w hw).1)
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ hL₁_nn]
      exact ((fderiv ℂ Y₁ (Φ₁ (s : ℂ) w)).le_opNorm (x - y)).trans
        (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    · intro s hs; exact ⟨hA_deriv s hs, trivial⟩
    · intro s hs; exact ⟨hB_deriv s hs, trivial⟩
  -- Extend `A - B = 0` to `ball 0 τ` via `analyticOnNhd_eqOn_zero_of_realSlice`.
  let E : (Fin 1 → ℂ) → (Fin d → ℂ) := fun z ↦ A (z 0) - B (z 0)
  have hE_an : AnalyticOnNhd ℂ E (ball (ofRealPi (0 : Fin 1 → ℝ)) τ) := by
    intro z hz
    have hz0 : z 0 ∈ ball (0 : ℂ) τ := by
      have := (dist_pi_lt_iff hτ).mp (mem_ball.mp hz) 0
      simpa using this
    let eval0 : (Fin 1 → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    exact AnalyticAt.comp (g := fun u ↦ A u - B u) (f := eval0)
      ((hA_an.sub hB_an) (z 0) hz0) (eval0.analyticAt z)
  have hE_real : ∀ x ∈ ball (0 : Fin 1 → ℝ) τ, E (ofRealPi x) = 0 := by
    intro x hx
    have hx0 : x 0 ∈ Ioo (-τ) τ := by
      have := (dist_pi_lt_iff hτ).mp (mem_ball.mp hx) 0
      rw [Set.mem_Ioo, ← abs_lt]
      simpa [dist_zero_right, Real.norm_eq_abs] using this
    simp only [E, ofRealPi_apply]
    exact sub_eq_zero.mpr (hreal_eq hx0)
  have ht_mem : (fun _ : Fin 1 ↦ t₀) ∈ ball (ofRealPi (0 : Fin 1 → ℝ)) τ := by
    rw [mem_ball, dist_pi_lt_iff hτ]; intro _; simpa using mem_ball.mp ht₀
  exact sub_eq_zero.mp
    (analyticOnNhd_eqOn_zero_of_realSlice hτ hE_an hE_real (fun _ ↦ t₀) ht_mem)

/-- Inductive multi-flow with parameter `w` for `s` pairwise commuting holomorphic vector fields. -/
private lemma exists_commuting_flow_param {d : ℕ} (s : ℕ)
    {Y : Fin s → (Fin d → ℂ) → (Fin d → ℂ)} {p₀ : Fin d → ℂ} {R : ℝ}
    (hR : 0 < R) (hY : ∀ a, AnalyticOnNhd ℂ (Y a) (ball p₀ R))
    (hcomm : ∀ a b, ∀ z ∈ ball p₀ R, VectorField.lieBracket ℂ (Y a) (Y b) z = 0) :
    ∃ (ρ r : ℝ) (Ψ : (Fin s → ℂ) → (Fin d → ℂ) → (Fin d → ℂ)),
      0 < ρ ∧ 0 < r ∧ r ≤ R / 4 ∧
      AnalyticOnNhd ℂ (Function.uncurry Ψ) (ball (0 : Fin s → ℂ) ρ ×ˢ ball p₀ r) ∧
      (∀ w ∈ ball p₀ r, Ψ 0 w = w) ∧
      (∀ t ∈ ball (0 : Fin s → ℂ) ρ, ∀ w ∈ ball p₀ r,
        Ψ t w ∈ ball p₀ (R / 2)) ∧
      (∀ t ∈ ball (0 : Fin s → ℂ) ρ, ∀ w ∈ ball p₀ r, ∀ a : Fin s,
        fderiv ℂ (fun u ↦ Ψ u w) t (Pi.single a 1) = Y a (Ψ t w)) ∧
      (∀ (x₀ : Fin d → ℝ), p₀ = ofRealPi x₀ →
        (∀ a, ∀ x ∈ ball x₀ R, ∀ i, (Y a (ofRealPi x) i).im = 0) →
        ∀ t ∈ ball (0 : Fin s → ℝ) ρ, ∀ x ∈ ball x₀ r, ∀ i,
          (Ψ (ofRealPi t) (ofRealPi x) i).im = 0) := by
  induction s with
  | zero =>
    refine ⟨1, R / 4, fun _ w ↦ w, zero_lt_one, by linarith, le_rfl,
      fun q _ ↦ (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin d → ℂ)).analyticAt q,
      fun _ _ ↦ rfl, fun _ _ w hw ↦ ball_subset_ball (by linarith) hw,
      fun _ _ _ _ a ↦ Fin.elim0 a, fun x₀ hp₀ _ _ _ x _ i ↦ by simp⟩
  | succ s ih =>
    obtain ⟨ρ₁, r₁, Ψ₁, hρ₁, hr₁, hr₁R, hΨ₁_an, hΨ₁_zero, hΨ₁_mem,
        hΨ₁_der, hΨ₁_real⟩ :=
      ih (Y := fun a ↦ Y a.succ) (fun a ↦ hY a.succ) (fun a b ↦ hcomm a.succ b.succ)
    obtain ⟨τ₀, r₀, Φ₀, hτ₀, hr₀, hr₀R, hΦ₀_an, hΦ₀_zero, hΦ₀_ode,
        hΦ₀_real⟩ :=
      exists_holomorphic_flow hR (hY 0)
    -- Shrink `(ρ, r)` so `Ψ₁` maps `ball 0 ρ ×ˢ ball p₀ r` into `ball p₀ r₀`.
    have hcont0 : ContinuousAt (Function.uncurry Ψ₁) ((0 : Fin s → ℂ), p₀) :=
      (hΨ₁_an (0, p₀) ⟨mem_ball_self hρ₁, mem_ball_self hr₁⟩).continuousAt
    have hval0 : Function.uncurry Ψ₁ (0, p₀) = p₀ := hΨ₁_zero p₀ (mem_ball_self hr₁)
    have hpre : Function.uncurry Ψ₁ ⁻¹' ball p₀ r₀ ∈ 𝓝 ((0 : Fin s → ℂ), p₀) :=
      hcont0.preimage_mem_nhds (by rw [hval0]; exact ball_mem_nhds p₀ hr₀)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
    let ρ : ℝ := min τ₀ (min ρ₁ δ)
    let r : ℝ := min r₁ (min r₀ δ)
    have hρ : 0 < ρ := lt_min hτ₀ (lt_min hρ₁ hδ_pos)
    have hr : 0 < r := lt_min hr₁ (lt_min hr₀ hδ_pos)
    have hρ_τ₀ : ρ ≤ τ₀ := min_le_left _ _
    have hρ_ρ₁ : ρ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_δ : ρ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    have hr_r₁ : r ≤ r₁ := min_le_left _ _
    have hr_r₀ : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hr_δ : r ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    let tail : (Fin (s + 1) → ℂ) → (Fin s → ℂ) := fun t i ↦ t i.succ
    let Ψ : (Fin (s + 1) → ℂ) → (Fin d → ℂ) → (Fin d → ℂ) :=
      fun t w ↦ Φ₀ (t 0) (Ψ₁ (tail t) w)
    have htail_mem : ∀ t ∈ ball (0 : Fin (s + 1) → ℂ) ρ,
        tail t ∈ ball (0 : Fin s → ℂ) ρ := by
      intro t ht
      rw [mem_ball, dist_pi_lt_iff hρ] at ht ⊢
      intro i; exact ht i.succ
    have h0_mem : ∀ t ∈ ball (0 : Fin (s + 1) → ℂ) ρ, t 0 ∈ ball (0 : ℂ) τ₀ := by
      intro t ht
      have := (dist_pi_lt_iff hρ).mp (mem_ball.mp ht) 0
      exact (mem_ball.mpr this).trans_le hρ_τ₀ |> fun h ↦ h
    have hΨ₁_r₀ : ∀ t ∈ ball (0 : Fin (s + 1) → ℂ) ρ, ∀ w ∈ ball p₀ r,
        Ψ₁ (tail t) w ∈ ball p₀ r₀ := by
      intro t ht w hw
      refine hδ_sub (show (tail t, w) ∈ ball ((0 : Fin s → ℂ), p₀) δ from ?_)
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.mp (htail_mem t ht)).trans_le hρ_δ, (mem_ball.mp hw).trans_le hr_δ⟩
    refine ⟨ρ, r, Ψ, hρ, hr, hr_r₁.trans hr₁R, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨t, w⟩ ⟨ht, hw⟩
      have hmap : AnalyticAt ℂ (fun q : (Fin (s + 1) → ℂ) × (Fin d → ℂ) ↦
          (q.1 0, Ψ₁ (tail q.1) q.2)) (t, w) := by
        have hhead : AnalyticAt ℂ
            (fun q : (Fin (s + 1) → ℂ) × (Fin d → ℂ) ↦ q.1 0) (t, w) :=
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (s + 1))).comp
            (ContinuousLinearMap.fst ℂ _ _)).analyticAt (t, w)
        have htl : AnalyticAt ℂ
            (fun q : (Fin (s + 1) → ℂ) × (Fin d → ℂ) ↦ (tail q.1, q.2)) (t, w) := by
          let htlL : (Fin (s + 1) → ℂ) →L[ℂ] (Fin s → ℂ) :=
            ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℂ) i.succ
          let pairL : ((Fin (s + 1) → ℂ) × (Fin d → ℂ)) →L[ℂ]
              ((Fin s → ℂ) × (Fin d → ℂ)) :=
            (htlL.comp (ContinuousLinearMap.fst ℂ _ _)).prod (ContinuousLinearMap.snd ℂ _ _)
          exact pairL.analyticAt (t, w)
        exact hhead.prod (AnalyticAt.comp (g := Function.uncurry Ψ₁)
          (f := fun q : (Fin (s + 1) → ℂ) × (Fin d → ℂ) ↦ (tail q.1, q.2))
          (hΨ₁_an (tail t, w) ⟨ball_subset_ball hρ_ρ₁ (htail_mem t ht),
            ball_subset_ball hr_r₁ hw⟩) htl)
      exact AnalyticAt.comp (g := Function.uncurry Φ₀)
        (f := fun q : (Fin (s + 1) → ℂ) × (Fin d → ℂ) ↦ (q.1 0, Ψ₁ (tail q.1) q.2))
        (hΦ₀_an (t 0, Ψ₁ (tail t) w) ⟨h0_mem t ht, hΨ₁_r₀ t ht w hw⟩) hmap
    · intro w hw
      dsimp only [Ψ, tail]
      have h0 : (fun i : Fin s ↦ (0 : Fin (s + 1) → ℂ) i.succ) = 0 := rfl
      rw [Pi.zero_apply, h0, hΨ₁_zero w (ball_subset_ball hr_r₁ hw),
        hΦ₀_zero w (ball_subset_ball hr_r₀ hw)]
    · intro t ht w hw
      have ht0 : t 0 ∈ ball (0 : ℂ) τ₀ := h0_mem t ht
      exact (hΦ₀_ode (t 0) ht0 (Ψ₁ (tail t) w) (hΨ₁_r₀ t ht w hw)).1
    · intro t ht w hw a
      have ht0 : t 0 ∈ ball (0 : ℂ) τ₀ := h0_mem t ht
      have htt : tail t ∈ ball (0 : Fin s → ℂ) ρ₁ :=
        ball_subset_ball hρ_ρ₁ (htail_mem t ht)
      have hwr₁ : w ∈ ball p₀ r₁ := ball_subset_ball hr_r₁ hw
      have hΨ₁w : Ψ₁ (tail t) w ∈ ball p₀ r₀ := hΨ₁_r₀ t ht w hw
      have hΨ_diff : DifferentiableAt ℂ (fun u ↦ Ψ u w) t := by
        let htlL : (Fin (s + 1) → ℂ) →L[ℂ] (Fin s → ℂ) :=
          ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℂ) i.succ
        have hinner : AnalyticAt ℂ (fun u ↦ Ψ₁ (tail u) w) t :=
          AnalyticAt.comp (g := Function.uncurry Ψ₁) (f := fun u ↦ (tail u, w))
            (hΨ₁_an (tail t, w) ⟨htt, hwr₁⟩) ((htlL.analyticAt t).prod analyticAt_const)
        have hcomp : AnalyticAt ℂ (fun u ↦ Φ₀ (u 0) (Ψ₁ (tail u) w)) t :=
          AnalyticAt.comp (g := Function.uncurry Φ₀) (f := fun u ↦ (u 0, Ψ₁ (tail u) w))
            (hΦ₀_an (t 0, Ψ₁ (tail t) w) ⟨ht0, hΨ₁w⟩)
            (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (s + 1))).analyticAt t).prod hinner)
        exact hcomp.differentiableAt
      refine Fin.cases ?_ (fun b ↦ ?_) a
      · -- Coordinate `0`: differentiate along `z ↦ t + z • e₀`.
        let e₀ : Fin (s + 1) → ℂ := Pi.single 0 1
        have hline : HasDerivAt (fun z : ℂ ↦ t + z • e₀) e₀ 0 :=
          (hasDerivAt_const_add_iff t).mpr
            (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const e₀)
        have h1 : HasDerivAt (fun z : ℂ ↦ Ψ (t + z • e₀) w)
            (fderiv ℂ (fun u ↦ Ψ u w) t e₀) 0 := by
          have hfd : HasFDerivAt (fun u ↦ Ψ u w) (fderiv ℂ (fun u ↦ Ψ u w) t)
              (t + (0 : ℂ) • e₀) := by simpa using hΨ_diff.hasFDerivAt
          simpa only [Function.comp_def] using! hfd.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ ↦ Φ₀ (t 0 + z) (Ψ₁ (tail t) w))
            (Y 0 (Φ₀ (t 0) (Ψ₁ (tail t) w))) 0 := by
          have hadd : HasDerivAt (fun z : ℂ ↦ t 0 + z) 1 (0 : ℂ) :=
            (hasDerivAt_const_add_iff (t 0)).mpr (hasDerivAt_id (0 : ℂ))
          have houter : HasDerivAt (fun z ↦ Φ₀ z (Ψ₁ (tail t) w))
              (Y 0 (Φ₀ (t 0) (Ψ₁ (tail t) w))) (t 0 + 0) := by
            simpa using (hΦ₀_ode (t 0) ht0 (Ψ₁ (tail t) w) hΨ₁w).2
          simpa only [Function.comp_def, one_smul] using! HasDerivAt.scomp (0 : ℂ) houter hadd
        have hfun : (fun z : ℂ ↦ Ψ (t + z • e₀) w) =
            (fun z : ℂ ↦ Φ₀ (t 0 + z) (Ψ₁ (tail t) w)) := by
          ext z i
          have ht_eq : tail (t + z • e₀) = tail t := by ext j; simp [tail, e₀]
          simp [Ψ, e₀, ht_eq]
        rw [hfun] at h1
        exact h1.unique h2
      · -- Coordinate `b.succ`: chain rule through `Φ₀ (t 0)` + `flow_fderiv_commuting_field`.
        let eb₁ : Fin (s + 1) → ℂ := Pi.single b.succ 1
        let eb : Fin s → ℂ := Pi.single b 1
        have hline : HasDerivAt (fun z : ℂ ↦ t + z • eb₁) eb₁ 0 :=
          (hasDerivAt_const_add_iff t).mpr
            (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const eb₁)
        have h1 : HasDerivAt (fun z : ℂ ↦ Ψ (t + z • eb₁) w)
            (fderiv ℂ (fun u ↦ Ψ u w) t eb₁) 0 := by
          have hfd : HasFDerivAt (fun u ↦ Ψ u w) (fderiv ℂ (fun u ↦ Ψ u w) t)
              (t + (0 : ℂ) • eb₁) := by simpa using hΨ_diff.hasFDerivAt
          simpa only [Function.comp_def] using! hfd.comp_hasDerivAt 0 hline
        have hfun : (fun z : ℂ ↦ Ψ (t + z • eb₁) w) =
            (fun z : ℂ ↦ Φ₀ (t 0) (Ψ₁ (tail t + z • eb) w)) := by
          ext z i
          have ht_eq : tail (t + z • eb₁) = tail t + z • eb := by
            ext j
            by_cases hjb : j = b
            · subst hjb; simp [tail, eb₁, eb]
            · simp [tail, eb₁, eb, hjb, Fin.succ_inj]
          simp [Ψ, eb₁, ht_eq, Fin.succ_ne_zero]
        have hline' : HasDerivAt (fun z : ℂ ↦ tail t + z • eb) eb 0 :=
          (hasDerivAt_const_add_iff (tail t)).mpr
            (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const eb)
        have hΨ₁_diff : DifferentiableAt ℂ (fun u ↦ Ψ₁ u w) (tail t) :=
          (AnalyticAt.comp (g := Function.uncurry Ψ₁) (f := fun u ↦ (u, w))
            (hΨ₁_an (tail t, w) ⟨htt, hwr₁⟩)
            (analyticAt_id.prod analyticAt_const)).differentiableAt
        have hinner : HasDerivAt (fun z : ℂ ↦ Ψ₁ (tail t + z • eb) w)
            (Y b.succ (Ψ₁ (tail t) w)) 0 := by
          have h := (by simpa using hΨ₁_diff.hasFDerivAt :
            HasFDerivAt (fun u ↦ Ψ₁ u w) (fderiv ℂ (fun u ↦ Ψ₁ u w) (tail t))
              (tail t + (0 : ℂ) • eb)).comp_hasDerivAt 0 hline'
          rwa [hΨ₁_der (tail t) htt w hwr₁ b] at h
        have hΦ₀_diff : DifferentiableAt ℂ (Φ₀ (t 0)) (Ψ₁ (tail t) w) :=
          (AnalyticAt.comp (g := Function.uncurry Φ₀) (f := fun u ↦ (t 0, u))
            (hΦ₀_an (t 0, Ψ₁ (tail t) w) ⟨ht0, hΨ₁w⟩)
            (analyticAt_const.prod analyticAt_id)).differentiableAt
        have h2 : HasDerivAt (fun z : ℂ ↦ Φ₀ (t 0) (Ψ₁ (tail t + z • eb) w))
            (fderiv ℂ (Φ₀ (t 0)) (Ψ₁ (tail t) w) (Y b.succ (Ψ₁ (tail t) w))) 0 :=
          (by simpa using hΦ₀_diff.hasFDerivAt :
            HasFDerivAt (Φ₀ (t 0)) (fderiv ℂ (Φ₀ (t 0)) (Ψ₁ (tail t) w))
              (Ψ₁ (tail t + (0 : ℂ) • eb) w)).comp_hasDerivAt 0 hinner
        rw [hfun] at h1
        rw [h1.unique h2]
        exact flow_fderiv_commuting_field hR hτ₀ hr₀ hr₀R (hY 0) (hY b.succ)
          (hcomm 0 b.succ) hΦ₀_an hΦ₀_zero hΦ₀_ode (t 0) ht0 (Ψ₁ (tail t) w) hΨ₁w
    · intro x₀ hp₀ hY_real t ht x hx i
      have ht_tail : (fun j : Fin s ↦ t j.succ) ∈ ball (0 : Fin s → ℝ) ρ₁ := by
        rw [mem_ball, dist_pi_lt_iff hρ₁]
        intro j
        exact ((dist_pi_lt_iff hρ).mp (mem_ball.mp ht) j.succ).trans_le hρ_ρ₁
      have hx₁ : x ∈ ball x₀ r₁ := ball_subset_ball hr_r₁ hx
      have him₁ : ∀ j, (Ψ₁ (ofRealPi (fun k : Fin s ↦ t k.succ)) (ofRealPi x) j).im = 0 :=
        hΨ₁_real x₀ hp₀ (fun a ↦ hY_real a.succ) _ ht_tail x hx₁
      let y : Fin d → ℝ :=
        fun j ↦ (Ψ₁ (ofRealPi (fun k : Fin s ↦ t k.succ)) (ofRealPi x) j).re
      have hy_eq : ofRealPi y = Ψ₁ (ofRealPi (fun k : Fin s ↦ t k.succ)) (ofRealPi x) := by
        funext j
        exact Complex.ext (by simp [y]) (by simp [him₁ j])
      have htail_real : tail (ofRealPi t) = ofRealPi (fun k : Fin s ↦ t k.succ) := by
        ext k; simp [tail]
      have ht_c : ofRealPi t ∈ ball (0 : Fin (s + 1) → ℂ) ρ := by
        simpa [mem_ball, dist_eq_norm] using ht
      have hx_c : ofRealPi x ∈ ball p₀ r := by
        rw [hp₀]; simpa [mem_ball, dist_ofRealPi] using hx
      have hy_ball : y ∈ ball x₀ r₀ := by
        have h := hΨ₁_r₀ (ofRealPi t) ht_c (ofRealPi x) hx_c
        rw [hp₀, htail_real, ← hy_eq] at h
        simpa [mem_ball, dist_ofRealPi] using h
      have ht0_abs : |t 0| < τ₀ := by
        have := ((dist_pi_lt_iff hρ).mp (mem_ball.mp ht) 0).trans_le hρ_τ₀
        simpa [dist_zero_right, Real.norm_eq_abs] using this
      dsimp only [Ψ]
      rw [ofRealPi_apply, htail_real, ← hy_eq]
      exact hΦ₀_real x₀ hp₀ (hY_real 0) (t 0) ht0_abs y hy_ball i

/-- Simultaneous local holomorphic flow map for `s` pairwise commuting holomorphic vector fields
`Y : Fin s → (Fin d → ℂ) → (Fin d → ℂ)` starting at `p₀`. -/
theorem exists_commuting_flow_map {d s : ℕ}
    {Y : Fin s → (Fin d → ℂ) → (Fin d → ℂ)} {p₀ : Fin d → ℂ} {R : ℝ}
    (hR : 0 < R) (hY : ∀ a, AnalyticOnNhd ℂ (Y a) (ball p₀ R))
    (hcomm : ∀ a b, ∀ z ∈ ball p₀ R, VectorField.lieBracket ℂ (Y a) (Y b) z = 0) :
    ∃ (ρ : ℝ) (Γ : (Fin s → ℂ) → (Fin d → ℂ)),
      0 < ρ ∧
      AnalyticOnNhd ℂ Γ (ball (0 : Fin s → ℂ) ρ) ∧
      Γ 0 = p₀ ∧
      (∀ t ∈ ball (0 : Fin s → ℂ) ρ, Γ t ∈ ball p₀ R) ∧
      (∀ t ∈ ball (0 : Fin s → ℂ) ρ, ∀ a : Fin s,
        fderiv ℂ Γ t (Pi.single a 1) = Y a (Γ t)) ∧
      (∀ (x₀ : Fin d → ℝ), p₀ = ofRealPi x₀ →
        (∀ a, ∀ x ∈ ball x₀ R, ∀ i, (Y a (ofRealPi x) i).im = 0) →
        ∀ t ∈ ball (0 : Fin s → ℝ) ρ, ∀ i, (Γ (ofRealPi t) i).im = 0) := by
  obtain ⟨ρ, r, Ψ, hρ, hr, _, hΨ_an, hΨ_zero, hΨ_mem, hΨ_der, hΨ_real⟩ :=
    exists_commuting_flow_param s hR hY hcomm
  refine ⟨ρ, fun t ↦ Ψ t p₀, hρ, ?_, hΨ_zero p₀ (mem_ball_self hr), ?_, ?_, ?_⟩
  · intro t ht
    exact AnalyticAt.comp (g := Function.uncurry Ψ) (f := fun u ↦ (u, p₀))
      (hΨ_an (t, p₀) ⟨ht, mem_ball_self hr⟩) (analyticAt_id.prod analyticAt_const)
  · intro t ht
    exact ball_subset_ball (by linarith) (hΨ_mem t ht p₀ (mem_ball_self hr))
  · intro t ht a
    exact hΨ_der t ht p₀ (mem_ball_self hr) a
  · intro x₀ hp₀ hY_real t ht i
    have h := hΨ_real x₀ hp₀ hY_real t ht x₀ (mem_ball_self hr) i
    rwa [← hp₀] at h

end

end Complex

