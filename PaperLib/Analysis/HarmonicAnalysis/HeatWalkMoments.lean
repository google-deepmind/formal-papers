module

public import PaperLib.Analysis.HarmonicAnalysis.HeatWalkProcesses
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Moment Convergence and Plancherel Energy Bounds for Heat-Walk Martingales

This module proves `L^r` convergence of the backward heat-extension martingale `heatWalkM`,
Plancherel identities for spatial derivatives of heat extensions, and the uniform `L^2(dx × ν)`
energy bound for the dual-transpose subordinated Rademacher martingale `heatWalkN`.

## Main definitions

* `PaperLib.HarmonicAnalysis.coordSchwartz`: coordinate projection of a matrix-valued
  Schwartz function as a real-valued Schwartz function.
* `PaperLib.HarmonicAnalysis.coordSchwartzℂ`: complexification of `coordSchwartz`.

## Main results

* `PaperLib.HarmonicAnalysis.eLpNorm_heatWalkAvgStepErr_le`: `L^p` bound `O((T / N)^2)` on
  the one-step discrete Laplacian bias term `heatWalkAvgStepErr`.
* `PaperLib.HarmonicAnalysis.tendsto_heatWalkM_rpow_integral`: convergence of the
  `L^r(dx × ν)` moment of `heatWalkM F T N N` to `∫ x, ‖F x‖ ^ r` for `1 < r`.
* `PaperLib.HarmonicAnalysis.integral_heatExt_lineDeriv_mul_plancherel`: Plancherel
  formula for products of spatial derivatives of heat extensions of scalar Schwartz functions.
* `PaperLib.HarmonicAnalysis.heatWalkN_L2_bound`: uniform `L^2(dx × ν)` bound
  `∫ x, ∫ ω, ‖heatWalkN (negTransposeOp d (Fin d)) F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d) ≤`
  `∫ x, ‖F x‖ ^ 2`.

## References

* R. Bañuelos and G. Wang, *Sharp inequalities for martingales with applications to the
  Beurling-Ahlfors and Riesz transforms*, Duke Math. J. 80 (1995), 575–600.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform

namespace PaperLib.HarmonicAnalysis

/-- Uniform `L^p` bound `O((T / N)^2)` on the one-step discrete Laplacian bias term
`heatWalkAvgStepErr`. -/
theorem eLpNorm_heatWalkAvgStepErr_le {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {p : ENNReal} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {N k : ℕ}, 0 < T → 1 ≤ N → k < N →
      ∀ ω : RademacherSpace N d,
        eLpNorm (fun x ↦ heatWalkAvgStepErr F T N k x ω) p
            (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (C * (T / N) ^ 2) := by
  obtain ⟨C, hC_nn, hC⟩ := heatExt_expected_step_error F hp
  refine ⟨C, hC_nn, ?_⟩
  intro T N k hT hN hk ω
  set h : ℝ := T / N
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos hT hN0
  have ht : h ≤ T - (k : ℝ) * h := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hkh : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right hk1 hh.le).trans_eq (by dsimp [h]; field_simp [hN0.ne'])
    push_cast at hkh; linarith
  have heq : (fun x ↦ heatWalkAvgStepErr F T N k x ω) =
      (fun y ↦ ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
          heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) -
        heatExt F (T - (k : ℝ) * h) y) ∘
      (fun x ↦ x + rademacherWalk N d (Real.sqrt (2 * h)) k ω) := by
    funext x; rw [Function.comp_apply, heatWalkAvgStepErr_apply]
    dsimp only [h]
    have ht' : T - ((k + 1 : ℕ) : ℝ) * (T / N) = T - (k : ℝ) * (T / N) - (T / N) := by
      push_cast; ring
    rw [ht']
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
            heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) -
          heatExt F (T - (k : ℝ) * h) y)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine AEStronglyMeasurable.sub ?_ ?_
    · refine (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d → Bool))
        (f := fun s y ↦ heatExt F (T - (k : ℝ) * (T / N) - (T / N))
          (y + Real.sqrt (2 * h) • signVec s))
        fun s _ ↦ ?_).const_smul ((2 : ℝ) ^ d)⁻¹
      exact ((continuousOn_heatExt F).comp_continuous
        (Continuous.prodMk (continuous_const (y := T - (k : ℝ) * (T / N) - (T / N)))
          (continuous_id.add continuous_const))
        (fun y ↦ ⟨Set.mem_Ici.mpr (by dsimp [h] at hh ht ⊢; linarith),
          Set.mem_univ _⟩)).aestronglyMeasurable
    · exact ((continuousOn_heatExt F).comp_continuous
        (Continuous.prodMk (continuous_const (y := T - (k : ℝ) * (T / N))) continuous_id)
        (fun y ↦ ⟨Set.mem_Ici.mpr (by dsimp [h] at hh ht ⊢; linarith),
          Set.mem_univ _⟩)).aestronglyMeasurable
  rw [heq, eLpNorm_comp_measurePreserving hmeas (measurePreserving_add_right volume _)]
  exact hC hh ht

/-- Representation of the `L^r` integral of a norm as the `r`-th power of `eLpNorm`. -/
theorem integral_norm_rpow_eq_eLpNorm_toReal_rpow {d : ℕ} {H : Type*}
    [NormedAddCommGroup H]
    {f : EuclideanSpace ℝ (Fin d) → H} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal r) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ r =
      ((eLpNorm f (ENNReal.ofReal r)
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal) ^ r := by
  set p : ENNReal := ENNReal.ofReal r
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : p.toReal = r := ENNReal.toReal_ofReal hr.le
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f x‖ ^ r) volume := by
    simpa [htoReal] using hf.integrable_norm_rpow hp0 hptop
  have heq : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ r) =
      (eLpNorm f p volume) ^ r := by
    rw [eLpNorm_eq_eLpNorm' hp0 hptop hf.aestronglyMeasurable, htoReal,
      eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  have h1 := congr_arg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
    ← ENNReal.toReal_rpow] at h1
  exact h1

private lemma memLp_heatWalkAvgStepErr {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (T : ℝ) (N k : ℕ) (ω : RademacherSpace N d) {p : ENNReal} (hp : 1 ≤ p) :
    MemLp (fun x ↦ heatWalkAvgStepErr F T N k x ω) p
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have heq : (fun x ↦ heatWalkAvgStepErr F T N k x ω) =
      fun x ↦ ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
          heatExt F (T - ((k + 1 : ℕ) : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω +
              Real.sqrt (2 * (T / N)) • signVec s) -
        heatExt F (T - (k : ℝ) * (T / N))
          (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) := by
    funext x; exact heatWalkAvgStepErr_apply F T N k x ω
  rw [heq]
  refine MemLp.sub ?_ (memLp_heatExt_any_time_comp_add F hp _ _)
  refine MemLp.const_smul (memLp_finsetSum Finset.univ fun s _ ↦ ?_) ((2 : ℝ) ^ d)⁻¹
  simpa [add_assoc] using memLp_heatExt_any_time_comp_add F hp _ _

/-- `L^r` convergence of `heatWalkM F T N N` to `F` as `N → ∞`, for `1 < r` and `T > 0`. -/
theorem tendsto_heatWalkM_rpow_integral {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {r T : ℝ} (hr : 1 < r) (hT : 0 < T) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂(rademacherMeasure N d))
      Filter.atTop
      (nhds (∫ x : EuclideanSpace ℝ (Fin d), ‖F x‖ ^ r)) := by
  set p : ENNReal := ENNReal.ofReal r
  have hr0 : 0 < r := by linarith
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hr.le
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : p.toReal = r := ENNReal.toReal_ofReal hr0.le
  obtain ⟨C, hC_nn, hC⟩ := eLpNorm_heatWalkAvgStepErr_le F hp1
  have hF_memLp : MemLp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) p
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := F.memLp p hp0
  have hF_norm_eq : ∫ x : EuclideanSpace ℝ (Fin d), ‖F x‖ ^ r =
      ((eLpNorm (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) p
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal) ^ r :=
    integral_norm_rpow_eq_eLpNorm_toReal_rpow hr0 hF_memLp
  have hdiff_bound : ∀ {N : ℕ}, 1 ≤ N → ∀ ω : RademacherSpace N d,
      |(eLpNorm (fun x ↦ heatWalkM F T N N x ω) p
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal -
        (eLpNorm (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) p
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal| ≤
        C * T ^ 2 / N := by
    intro N hN ω
    set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d) :=
      fun x ↦ F (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω)
    set err_fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d) :=
      fun x ↦ ∑ k ∈ Finset.range N, heatWalkAvgStepErr F T N k x ω
    have hg_eLp : eLpNorm g p volume = eLpNorm (F : _ → _) p volume :=
      eLpNorm_comp_measurePreserving hF_memLp.aestronglyMeasurable
        (measurePreserving_add_right volume _)
    have herr_memLp : MemLp err_fn p volume :=
      memLp_finsetSum (Finset.range N) fun k _ ↦ memLp_heatWalkAvgStepErr F T N k ω hp1
    have hM_memLp : MemLp (fun x ↦ heatWalkM F T N N x ω) p volume :=
      memLp_heatWalkM F T N N ω hp1
    have hM_eq : (fun x ↦ heatWalkM F T N N x ω) = g - err_fn := by
      funext x; exact heatWalkM_final_eq F T hN x ω
    have herr_eLp : (eLpNorm err_fn p volume).toReal ≤ C * T ^ 2 / N := by
      have htri : eLpNorm err_fn p volume ≤
          ∑ k ∈ Finset.range N, eLpNorm (fun x ↦ heatWalkAvgStepErr F T N k x ω) p volume := by
        have herr_sum : err_fn = ∑ k ∈ Finset.range N, fun x ↦ heatWalkAvgStepErr F T N k x ω := by
          funext x; simp [err_fn]
        rw [herr_sum]
        exact eLpNorm_sum_le hp1
      have hsum_le : ∑ k ∈ Finset.range N,
            eLpNorm (fun x ↦ heatWalkAvgStepErr F T N k x ω) p volume ≤
          ∑ _ ∈ Finset.range N, ENNReal.ofReal (C * (T / N) ^ 2) :=
        Finset.sum_le_sum fun k hk ↦ hC hT hN (Finset.mem_range.mp hk) ω
      have htot : eLpNorm err_fn p volume ≤ ENNReal.ofReal (C * T ^ 2 / N) := by
        refine htri.trans (hsum_le.trans ?_)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
        rw [div_pow]; field_simp [hN0]; exact le_rfl
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans
        (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    have hg_memLp : MemLp g p volume :=
      hF_memLp.comp_measurePreserving (measurePreserving_add_right volume _)
    have h1 : (eLpNorm (fun x ↦ heatWalkM F T N N x ω) p volume).toReal -
          (eLpNorm g p volume).toReal ≤ (eLpNorm err_fn p volume).toReal := by
      have h := eLpNorm_sub_le (μ := volume) (f := g) (g := err_fn) hp1
      have hfin_g : eLpNorm g p volume ≠ ⊤ := hg_memLp.eLpNorm_lt_top.ne
      have hfin_e : eLpNorm err_fn p volume ≠ ⊤ := herr_memLp.eLpNorm_lt_top.ne
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_g, hfin_e⟩) h
      rw [ENNReal.toReal_add hfin_g hfin_e] at this
      rw [hM_eq]; linarith
    have h2 : (eLpNorm g p volume).toReal -
          (eLpNorm (fun x ↦ heatWalkM F T N N x ω) p volume).toReal ≤
        (eLpNorm err_fn p volume).toReal := by
      have hg_eq : g = (fun x ↦ heatWalkM F T N N x ω) + err_fn := by rw [hM_eq]; abel
      have h := eLpNorm_add_le (μ := volume) (f := fun x ↦ heatWalkM F T N N x ω) (g := err_fn) hp1
      have hfin_M : eLpNorm (fun x ↦ heatWalkM F T N N x ω) p volume ≠ ⊤ :=
        hM_memLp.eLpNorm_lt_top.ne
      have hfin_e : eLpNorm err_fn p volume ≠ ⊤ := herr_memLp.eLpNorm_lt_top.ne
      rw [← hg_eq] at h
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_M, hfin_e⟩) h
      rw [ENNReal.toReal_add hfin_M hfin_e] at this
      linarith
    rw [hg_eLp] at h1 h2
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans herr_eLp
  set aF : ℝ := (eLpNorm (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) p
    (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal
  have hcont_rpow : ContinuousAt (fun t : ℝ ↦ t ^ r) aF :=
    Real.continuousAt_rpow_const aF r (Or.inr hr0.le)
  rw [hF_norm_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_rpow ε hε
  have hCT_tend : Filter.Tendsto (fun N : ℕ ↦ C * T ^ 2 / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hCT_tend δ hδ_pos
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN_ge : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hCT_lt : C * T ^ 2 / (N : ℝ) < δ := by
    have h0 := hN₀ N hN_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0
  have hω_close : ∀ ω : RademacherSpace N d,
      |(∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkM F T N N x ω‖ ^ r) - aF ^ r| < ε := by
    intro ω
    have h_eq : ∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkM F T N N x ω‖ ^ r =
        ((eLpNorm (fun x ↦ heatWalkM F T N N x ω) p volume).toReal) ^ r :=
      integral_norm_rpow_eq_eLpNorm_toReal_rpow hr0 (memLp_heatWalkM F T N N ω hp1)
    rw [h_eq]
    have hdist : dist ((eLpNorm (fun x ↦ heatWalkM F T N N x ω) p volume).toReal) aF < δ := by
      rw [Real.dist_eq]; exact (hdiff_bound hN1 ω).trans_lt hCT_lt
    simpa [Real.dist_eq] using hδ hdist
  have hswap : ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂(rademacherMeasure N d) =
      ∫ ω : RademacherSpace N d,
        (∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkM F T N N x ω‖ ^ r) ∂(rademacherMeasure N d) := by
    have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂(rademacherMeasure N d)) =
        fun x ↦ ∑ ω : RademacherSpace N d,
          (rademacherMeasure N d).real {ω} * ‖heatWalkM F T N N x ω‖ ^ r := by
      ext x; rw [integral_fintype .of_finite]; rfl
    have hint_x : ∀ ω : RademacherSpace N d,
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖heatWalkM F T N N x ω‖ ^ r) volume := by
      intro ω; simpa [htoReal] using (memLp_heatWalkM F T N N ω hp1).integrable_norm_rpow hp0 hptop
    rw [hfin, integral_finsetSum Finset.univ (fun ω _ ↦ (hint_x ω).const_mul _),
      integral_fintype (Integrable.of_finite)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [integral_const_mul]; rfl
  rw [Real.dist_eq, hswap]
  have hconst : aF ^ r = ∫ _ : RademacherSpace N d, aF ^ r ∂(rademacherMeasure N d) := by
    rw [integral_const]; simp [probReal_univ]
  rw [hconst, ← integral_sub (.of_finite) (.of_finite)]
  calc |∫ ω : RademacherSpace N d,
        ((∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkM F T N N x ω‖ ^ r) - aF ^ r)
        ∂(rademacherMeasure N d)|
      ≤ ∫ ω : RademacherSpace N d,
          |(∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkM F T N N x ω‖ ^ r) - aF ^ r|
          ∂(rademacherMeasure N d) := abs_integral_le_integral_abs
    _ < ∫ _ : RademacherSpace N d, ε ∂(rademacherMeasure N d) := by
        have hne : (Finset.univ : Finset (RademacherSpace N d)).Nonempty := Finset.univ_nonempty
        rw [integral_fintype .of_finite, integral_fintype .of_finite]
        have hpos_sum : 0 < ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} := by
          have h1 : ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} = 1 := by
            have hconst1 := integral_const (μ := rademacherMeasure N d) (1 : ℝ)
            rw [integral_fintype .of_finite] at hconst1
            simp only [probReal_univ, smul_eq_mul, mul_one] at hconst1
            exact hconst1
          linarith
        simp only [smul_eq_mul]
        calc ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
              |(∫ x, ‖heatWalkM F T N N x ω‖ ^ r) - aF ^ r|
            ≤ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
                (Finset.univ.sup' hne fun ω' ↦
                  |(∫ x, ‖heatWalkM F T N N x ω'‖ ^ r) - aF ^ r|) :=
              Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun ω' ↦ |(∫ x, ‖heatWalkM F T N N x ω'‖ ^ r) - aF ^ r|)
                  (Finset.mem_univ ω)) ENNReal.toReal_nonneg
          _ = (∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω}) *
                (Finset.univ.sup' hne fun ω' ↦
                  |(∫ x, ‖heatWalkM F T N N x ω'‖ ^ r) - aF ^ r|) := by rw [Finset.sum_mul]
          _ < (∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω}) * ε := by
              refine mul_lt_mul_of_pos_left ?_ hpos_sum
              rw [Finset.sup'_lt_iff]
              exact fun ω _ ↦ hω_close ω
          _ = ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} * ε := by
              rw [Finset.sum_mul]
    _ = ε := by rw [integral_const]; simp [probReal_univ]

/-! ### Plancherel identities and uniform `L^2` bound for `heatWalkN` -/

/-- Real-valued `(i, l)` coordinate projection of a matrix-valued Schwartz function. -/
def coordSchwartz {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (i l : Fin d) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  SchwartzMap.postcompCLM (EuclideanSpace.proj (i, l)) F

/-- Complex-valued `(i, l)` coordinate projection of a matrix-valued Schwartz function. -/
def coordSchwartzℂ {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (i l : Fin d) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (coordSchwartz F i l)

/-- Pointwise evaluation formula for `coordSchwartz`. -/
theorem coordSchwartz_apply {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (i l : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordSchwartz F i l x = (F x).ofLp (i, l) := by
  rw [coordSchwartz]; rfl

/-- Pointwise evaluation formula for `coordSchwartzℂ`. -/
theorem coordSchwartzℂ_apply {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (i l : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordSchwartzℂ F i l x = ((F x).ofLp (i, l) : ℂ) := by
  rw [coordSchwartzℂ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, coordSchwartz_apply]

/-- Definitional unfolding of `coordSchwartzℂ` as postcomposition of `coordSchwartz`. -/
theorem coordSchwartzℂ_eq {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (i l : Fin d) :
    coordSchwartzℂ F i l =
      SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (coordSchwartz F i l) := by
  rw [coordSchwartzℂ]

/-- Commutation of coordinate projection with the heat extension `heatExt`. -/
theorem heatExt_coord_eq {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (i l : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (heatExt F t x).ofLp (i, l) = heatExt (coordSchwartz F i l) t x := by
  rw [coordSchwartz]
  exact clm_heatExt_eq (EuclideanSpace.proj (i, l)) F t x

/-- Commutation of coordinate projection with directional derivatives on Schwartz space. -/
theorem coordSchwartz_lineDerivOp {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (m i l : Fin d) :
    coordSchwartz (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F) i l =
      LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) (coordSchwartz F i l) := by
  ext x
  rw [coordSchwartz_apply, SchwartzMap.lineDerivOp_apply, SchwartzMap.lineDerivOp_apply]
  have hdiff : DifferentiableAt ℝ
      (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) x :=
    F.differentiableAt
  have h1 : lineDeriv ℝ (fun y ↦ coordSchwartz F i l y) x (EuclideanSpace.single m (1 : ℝ)) =
      (EuclideanSpace.proj (i, l))
        (lineDeriv ℝ (F : _ → _) x (EuclideanSpace.single m (1 : ℝ))) := by
    change lineDeriv ℝ ((EuclideanSpace.proj (i, l)) ∘ F) x (EuclideanSpace.single m (1 : ℝ)) = _
    rw [hdiff.lineDeriv_eq_fderiv,
      ((EuclideanSpace.proj (i, l)).differentiableAt.comp x hdiff).lineDeriv_eq_fderiv,
      fderiv_comp _ (EuclideanSpace.proj (i, l)).differentiableAt hdiff,
      (EuclideanSpace.proj (i, l) : _ →L[ℝ] ℝ).fderiv, ContinuousLinearMap.comp_apply]
  exact h1.symm

private lemma postcompCLM_ofReal_lineDerivOp {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (LineDeriv.lineDerivOp v f) =
      LineDeriv.lineDerivOp v (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f) := by
  ext x
  simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply, Complex.ofRealCLM_apply]
  have hdiff := f.differentiableAt (x := x)
  change ((lineDeriv ℝ (f : _ → _) x v : ℝ) : ℂ) = lineDeriv ℝ (Complex.ofRealCLM ∘ f) x v
  rw [hdiff.lineDeriv_eq_fderiv,
    (Complex.ofRealCLM.differentiableAt.comp x hdiff).lineDeriv_eq_fderiv,
    fderiv_comp _ Complex.ofRealCLM.differentiableAt hdiff,
    Complex.ofRealCLM.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

private lemma fourier_heatExt_coe {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) ξ =
      Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) h :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
  let hℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) h
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun η ↦
    Complex.exp (-((4 * Real.pi ^ 2 * t * ‖η‖ ^ 2 : ℝ) : ℂ)) • 𝓕 (hℂ : _ → ℂ) η
  have hcoe : (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) = 𝓕⁻ φ := by
    funext x
    have hfun : (hℂ : EuclideanSpace ℝ (Fin d) → ℂ) = fun y ↦ ((h y : ℝ) : ℂ) := rfl
    have h1 := coe_heatExt_eq_fourierInv h ht x
    simpa [φ, hfun] using h1
  have hnorm_le : ∀ η : EuclideanSpace ℝ (Fin d), ‖φ η‖ ≤ ‖(𝓕 hℂ) η‖ := fun η ↦ by
    dsimp only [φ]
    rw [smul_eq_mul, norm_mul]
    have hexp : ‖Complex.exp (-((4 * Real.pi ^ 2 * t * ‖η‖ ^ 2 : ℝ) : ℂ))‖ =
        Real.exp (-(4 * Real.pi ^ 2 * t * ‖η‖ ^ 2)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hexp]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hφ_int : Integrable φ volume :=
    ((𝓕 hℂ).integrable.norm).mono' (Continuous.aestronglyMeasurable (by
      refine Continuous.smul (Complex.continuous_exp.comp (Continuous.neg ?_)) (𝓕 hℂ).continuous
      exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))))
      (Filter.Eventually.of_forall hnorm_le)
  have hFφ_eq : 𝓕 φ = fun x ↦ ((heatExt h t (-x) : ℝ) : ℂ) := by
    funext x
    have h1 := Real.fourierInv_eq_fourier_neg φ (-x)
    simp only [neg_neg] at h1
    rw [← h1, ← hcoe]
  have hFφ_int : Integrable (𝓕 φ) volume := by
    rw [hFφ_eq]
    have h1 : Integrable (fun x ↦ (heatExt h t x : ℝ)) volume :=
      memLp_one_iff_integrable.mp (memLp_heatExt h le_rfl ht)
    exact (Complex.ofRealCLM.integrable_comp h1).comp_neg
  have hφ_cont : ContinuousAt φ ξ := Continuous.continuousAt <| by
    refine Continuous.smul (Complex.continuous_exp.comp (Continuous.neg ?_)) (𝓕 hℂ).continuous
    exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
  rw [hcoe]
  simpa [φ, hℂ, smul_eq_mul] using hφ_int.fourier_fourierInv_eq hFφ_int hφ_cont

private lemma memLp_heatExt_coe {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hm := memLp_heatExt h (by norm_num : (1 : ENNReal) ≤ 2) ht
  refine hm.mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · by_cases ht0 : 0 ≤ t
    · exact Complex.continuous_ofReal.comp ((continuousOn_heatExt h).comp_continuous
        (Continuous.prodMk (continuous_const (y := t)) continuous_id)
        (fun y ↦ ⟨ht0, Set.mem_univ _⟩))
    · exact absurd ht ht0
  · simp

private lemma integrable_heatExt_coe {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Complex.ofRealCLM.integrable_comp (memLp_one_iff_integrable.mp (memLp_heatExt h le_rfl ht))

/-- Plancherel formula for the `L^2` inner product of spatial derivatives of heat extensions. -/
theorem integral_heatExt_lineDeriv_mul_plancherel {d : ℕ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (m n : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) f) t x *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single n (1 : ℝ)) g) t x =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
          (ξ.ofLp m * ξ.ofLp n) *
            (inner ℂ (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f :
                EuclideanSpace ℝ (Fin d) → ℂ) ξ)
              (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g :
                EuclideanSpace ℝ (Fin d) → ℂ) ξ)).re := by
  let df := LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) f
  let dg := LineDeriv.lineDerivOp (EuclideanSpace.single n (1 : ℝ)) g
  let u := (memLp_heatExt_coe df ht).toLp (fun x ↦ ((heatExt df t x : ℝ) : ℂ))
  let v := (memLp_heatExt_coe dg ht).toLp (fun x ↦ ((heatExt dg t x : ℝ) : ℂ))
  have huv_re : ∫ x : EuclideanSpace ℝ (Fin d), heatExt df t x * heatExt dg t x =
      (inner ℂ u v).re := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℂ (u x) (v x)) =ᵐ[volume]
        fun x ↦ ((heatExt df t x * heatExt dg t x : ℝ) : ℂ) := by
      filter_upwards [(memLp_heatExt_coe df ht).coeFn_toLp,
        (memLp_heatExt_coe dg ht).coeFn_toLp] with x hux hvx
      rw [hux, hvx, RCLike.inner_apply]; simp [mul_comm, Complex.conj_ofReal]
    change _ = RCLike.re (∫ a, inner ℂ (u a) (v a))
    rw [← integral_re (L2.integrable_inner u v)]
    refine (integral_congr_ae (hae.mono fun x hx ↦ ?_)).symm
    dsimp only at hx; rw [hx]; simp
  rw [huv_re,
    ← (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).inner_map_map u v]
  let Fu : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 u
  let Fv : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 v
  let fℂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g
  have hFu_ae : (Fu : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        ((2 * Real.pi * Complex.I) * (ξ.ofLp m : ℂ) * 𝓕 (fℂ : _ → ℂ) ξ) := by
    filter_upwards [(integrable_heatExt_coe df ht).coeFn_fourier_toLp
      (memLp_heatExt_coe df ht)] with ξ hξ
    dsimp only [Fu, u] at hξ ⊢
    rw [hξ, fourier_heatExt_coe df ht ξ]
    congr 1
    rw [← SchwartzMap.fourier_coe]
    change (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM df)) ξ = _
    rw [postcompCLM_ofReal_lineDerivOp, SchwartzMap.fourier_lineDerivOp_eq]
    rw [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial, Complex.real_smul]
    simp only [fℂ, SchwartzMap.fourier_coe]
    ring
  have hFv_ae : (Fv : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        ((2 * Real.pi * Complex.I) * (ξ.ofLp n : ℂ) * 𝓕 (gℂ : _ → ℂ) ξ) := by
    filter_upwards [(integrable_heatExt_coe dg ht).coeFn_fourier_toLp
      (memLp_heatExt_coe dg ht)] with ξ hξ
    dsimp only [Fv, v] at hξ ⊢
    rw [hξ, fourier_heatExt_coe dg ht ξ]
    congr 1
    rw [← SchwartzMap.fourier_coe]
    change (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM dg)) ξ = _
    rw [postcompCLM_ofReal_lineDerivOp, SchwartzMap.fourier_lineDerivOp_eq]
    rw [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial, Complex.real_smul]
    simp only [gℂ, SchwartzMap.fourier_coe]
    ring
  change (inner ℂ Fu Fv).re = _
  rw [MeasureTheory.L2.inner_def]
  have hint_ae : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ inner ℂ (Fu ξ) (Fv ξ)) =ᵐ[volume]
      fun ξ ↦ ((4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
          ((ξ.ofLp m : ℝ) * (ξ.ofLp n : ℝ)) : ℝ) : ℂ) *
        inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ) := by
    filter_upwards [hFu_ae, hFv_ae] with ξ hξu hξv
    rw [hξu, hξv, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hexp_real : Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
        ↑(Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; congr 1; ring_nf
    have hexp_sq : Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
          Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) =
        Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_real, Complex.conj_ofReal]
    calc _ = (↑(Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
                Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
              (-(4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2)) *
              (↑(ξ.ofLp m) * ↑(ξ.ofLp n)) *
              (𝓕 (gℂ : _ → ℂ) ξ * starRingEnd ℂ (𝓕 (fℂ : _ → ℂ) ξ)) := by
            push_cast; ring
      _ = _ := by rw [hexp_sq, Complex.I_sq]; push_cast; ring
  change RCLike.re (∫ ξ, inner ℂ (Fu ξ) (Fv ξ)) = _
  rw [← integral_re (L2.integrable_inner Fu Fv)]
  rw [integral_congr_ae (hint_ae.mono fun ξ hξ ↦ congrArg RCLike.re hξ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [fℂ, gℂ]
  change ((4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
      (ξ.ofLp m * ξ.ofLp n) : ℝ) * inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re = _
  rw [Complex.re_ofReal_mul, mul_assoc]

/-- Uniform `L^2(dx × ν)` bound on `heatWalkN (negTransposeOp d (Fin d))`:
`∫ x, ∫ ω, ‖heatWalkN (negTransposeOp d (Fin d)) F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d) ≤`
`∫ x, ‖F x‖ ^ 2`. -/
theorem heatWalkN_L2_bound {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          ‖heatWalkN (negTransposeOp d (Fin d)) F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d) ≤
      ∫ x : EuclideanSpace ℝ (Fin d), ‖F x‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN
    have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace 0 d,
          ‖heatWalkN (negTransposeOp d (Fin d)) F T 0 0 x ω‖ ^ 2 ∂(rademacherMeasure 0 d)) =
        fun _ ↦ 0 := by ext x; simp [heatWalkN_zero]
    rw [hz, integral_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hswap : ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          ‖heatWalkN (negTransposeOp d (Fin d)) F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d) =
      ∑ k ∈ Finset.range N, ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ^ 2 ∂(rademacherMeasure N d) := by
    have hω_orth : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          ‖heatWalkN (negTransposeOp d (Fin d)) F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d) =
          ∑ k ∈ Finset.range N, ∫ ω : RademacherSpace N d,
            ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ^ 2 ∂(rademacherMeasure N d) := by
      intro x
      have hcoord : ∀ ω, ‖heatWalkN (negTransposeOp d (Fin d)) F T N N x ω‖ ^ 2 =
          ∑ q : Fin d × Fin d,
            (∑ k ∈ Finset.range N, ∑ m : Fin d,
              (heatWalkB F T N k x ω m).ofLp q * rademacherSign k m ω) ^ 2 := by
        intro ω; rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs]
        rw [heatWalkN_eq_sum]; congr 1
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul, negTransposeOp_apply, heatWalkA_apply,
          PiLp.smul_apply, smul_eq_mul, ← neg_mul, mul_comm]
        exact congrArg (· * rademacherSign k m ω) (heatWalkB_apply F T N k x ω m q).symm
      simp_rw [hcoord, sq]
      rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
      have hcross : ∀ q : Fin d × Fin d,
          ∫ ω : RademacherSpace N d,
            (∑ k ∈ Finset.range N, ∑ m : Fin d,
              (heatWalkB F T N k x ω m).ofLp q * rademacherSign k m ω) *
            (∑ j ∈ Finset.range N, ∑ n : Fin d,
              (heatWalkB F T N j x ω n).ofLp q * rademacherSign j n ω) ∂(rademacherMeasure N d) =
          ∑ k ∈ Finset.range N, ∑ m : Fin d,
            ∫ ω : RademacherSpace N d,
              (heatWalkB F T N k x ω m).ofLp q ^ 2 ∂(rademacherMeasure N d) := by
        intro q
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_finsetSum _ (fun _ _ ↦ .of_finite),
          Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun hk' ↦ absurd hk hk')]
        · rw [integral_finsetSum _ (fun _ _ ↦ .of_finite),
            Finset.sum_eq_single m (fun n _ hn ↦ ?_) (fun hm' ↦ absurd (Finset.mem_univ m) hm')]
          · have hsq := rademacher_sign_orthogonal_expectation (N := N) (d := d)
              (j := k) (k := k) (m₁ := m) (m₂ := m)
              (a := fun ω ↦ (heatWalkB F T N k x ω m).ofLp q)
              (b := fun ω ↦ (heatWalkB F T N k x ω m).ofLp q)
              (fun ω₁ ω₂ hω ↦ by rw [heatWalkB_prefixEq F T N k x m hω])
              (fun ω₁ ω₂ hω ↦ by rw [heatWalkB_prefixEq F T N k x m hω])
            simp only [Finset.mem_range.mp hk, and_self, ↓reduceIte] at hsq
            simpa [sq] using hsq
          · have h0 := rademacher_sign_orthogonal_expectation (N := N) (d := d)
              (j := k) (k := k) (m₁ := m) (m₂ := n)
              (a := fun ω ↦ (heatWalkB F T N k x ω m).ofLp q)
              (b := fun ω ↦ (heatWalkB F T N k x ω n).ofLp q)
              (fun ω₁ ω₂ hω ↦ by rw [heatWalkB_prefixEq F T N k x m hω])
              (fun ω₁ ω₂ hω ↦ by rw [heatWalkB_prefixEq F T N k x n hω])
            simp only [hn.symm, false_and, and_false, ↓reduceIte] at h0; exact h0
        · rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          have h0 := rademacher_sign_orthogonal_expectation (N := N) (d := d)
            (j := k) (k := j) (m₁ := m) (m₂ := n)
            (a := fun ω ↦ (heatWalkB F T N k x ω m).ofLp q)
            (b := fun ω ↦ (heatWalkB F T N j x ω n).ofLp q)
            (fun ω₁ ω₂ hω ↦ by rw [heatWalkB_prefixEq F T N k x m hω])
            (fun ω₁ ω₂ hω ↦ by rw [heatWalkB_prefixEq F T N j x n hω])
          simp only [hj.symm, false_and, ↓reduceIte] at h0; exact h0
      simp_rw [hcross]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← integral_finsetSum _ (fun _ _ ↦ .of_finite)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hcomm : ∑ q : Fin d × Fin d, ∑ m : Fin d, (heatWalkB F T N k x ω m).ofLp q ^ 2 =
          ∑ m : Fin d, ∑ q : Fin d × Fin d, (heatWalkB F T N k x ω m).ofLp q ^ 2 :=
        Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← sq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hω_orth]
    refine integral_finsetSum _ fun k _ ↦ ?_
    have hfin : (fun x ↦ ∫ ω : RademacherSpace N d,
          ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ^ 2 ∂(rademacherMeasure N d)) =
        fun x ↦ ∑ ω : RademacherSpace N d,
          (rademacherMeasure N d).real {ω} • ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ^ 2 := by
      ext x; rw [integral_fintype .of_finite]
    rw [hfin]
    refine integrable_finsetSum Finset.univ fun ω _ ↦ ?_
    have hm : ∀ m : Fin d,
        Integrable (fun x ↦ ‖heatWalkB F T N k x ω m‖ ^ 2) volume := fun m ↦
      (memLp_heatWalkB F T N k ω m (by norm_num : (1 : ENNReal) ≤ 2)).norm.integrable_sq
    exact (integrable_finsetSum Finset.univ fun m _ ↦ hm m).const_mul _
  rw [hswap]
  have hk_term : ∀ k ∈ Finset.range N,
      ∫ x : EuclideanSpace ℝ (Fin d),
          ∫ ω : RademacherSpace N d,
            ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ^ 2 ∂(rademacherMeasure N d) =
        2 * (T / N) * ∑ m : Fin d, ∑ i : Fin d, ∑ l : Fin d,
          ∫ x : EuclideanSpace ℝ (Fin d),
            (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N)) x).ofLp (i, l) ^ 2 := by
    intro k _
    have hsub : ∀ x ω, ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ^ 2 =
        ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2 :=
      fun x ω ↦ heatWalkB_subordination F T N k x ω
    simp_rw [hsub]
    have hswapω : ∫ x : EuclideanSpace ℝ (Fin d),
          ∫ ω : RademacherSpace N d,
            ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2 ∂(rademacherMeasure N d) =
        ∫ ω : RademacherSpace N d,
          (∫ x : EuclideanSpace ℝ (Fin d),
            ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2) ∂(rademacherMeasure N d) := by
      have hfin : (fun x ↦ ∫ ω : RademacherSpace N d,
            ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2 ∂(rademacherMeasure N d)) =
          fun x ↦ ∑ ω : RademacherSpace N d,
            (rademacherMeasure N d).real {ω} * ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2 := by
        ext x; rw [integral_fintype .of_finite]; rfl
      have hω_int : ∀ ω : RademacherSpace N d,
          Integrable (fun x ↦ (rademacherMeasure N d).real {ω} *
            ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2) volume := fun ω ↦ by
        have hm : ∀ m : Fin d,
            Integrable (fun x ↦ ‖heatWalkA F T N k x ω m‖ ^ 2) volume := fun m ↦
          (memLp_heatWalkA F T N k ω m (by norm_num : (1 : ENNReal) ≤ 2)).norm.integrable_sq
        exact (integrable_finsetSum Finset.univ fun m _ ↦ hm m).const_mul _
      rw [hfin, integral_finsetSum Finset.univ (fun ω _ ↦ hω_int ω),
        integral_fintype .of_finite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [integral_const_mul]; rfl
    rw [hswapω]
    have hconstω : ∀ ω : RademacherSpace N d,
        ∫ x : EuclideanSpace ℝ (Fin d), ∑ m : Fin d, ‖heatWalkA F T N k x ω m‖ ^ 2 =
          2 * (T / N) * ∑ m : Fin d, ∑ i : Fin d, ∑ l : Fin d,
            ∫ x : EuclideanSpace ℝ (Fin d),
              (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
                (T - (k : ℝ) * (T / N)) x).ofLp (i, l) ^ 2 := by
      intro ω
      have hm : ∀ m : Fin d,
          Integrable (fun x ↦ ‖heatWalkA F T N k x ω m‖ ^ 2) volume := fun m ↦
        (memLp_heatWalkA F T N k ω m (by norm_num : (1 : ENNReal) ≤ 2)).norm.integrable_sq
      rw [integral_finsetSum Finset.univ (fun m _ ↦ hm m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hA_sq : ∀ x, ‖heatWalkA F T N k x ω m‖ ^ 2 =
          2 * (T / N) * ∑ i : Fin d, ∑ l : Fin d,
            (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N))
              (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)).ofLp (i, l) ^ 2 := by
        intro x
        rw [heatWalkA_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp [Real.norm_eq_abs, sq_abs]
      simp_rw [hA_sq, integral_const_mul]
      rw [integral_add_right_eq_self (f := fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, ∑ l : Fin d,
          (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
            (T - (k : ℝ) * (T / N)) y).ofLp (i, l) ^ 2)]
      congr 1
      have hint_il : ∀ i l : Fin d,
          Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N)) x).ofLp (i, l) ^ 2) volume := fun i l ↦ by
        simp_rw [heatExt_coord_eq]
        simpa using (memLp_heatExt_any_time_comp_add
          (coordSchwartz (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F) i l)
          (by norm_num : (1 : ENNReal) ≤ 2) (T - (k : ℝ) * (T / N)) 0).integrable_sq
      rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
        hint_il i l]
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum Finset.univ fun l _ ↦ hint_il i l
    simp_rw [hconstω, integral_const, probReal_univ, one_smul]
  rw [Finset.sum_congr rfl hk_term]
  have hplanch : ∀ k ∈ Finset.range N,
      2 * (T / N) * ∑ m : Fin d, ∑ i : Fin d, ∑ l : Fin d,
          ∫ x : EuclideanSpace ℝ (Fin d),
            (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N)) x).ofLp (i, l) ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          (8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2 *
            Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
            ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
    intro k hk
    have hk_le : (k : ℝ) * (T / N) ≤ T := by
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      exact (mul_le_mul_of_nonneg_right hk' (by positivity)).trans_eq (by field_simp [hN0])
    have ht_nn : 0 ≤ T - (k : ℝ) * (T / N) := sub_nonneg.mpr hk_le
    have hcoord : ∀ m i l : Fin d,
        ∫ x : EuclideanSpace ℝ (Fin d),
            (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N)) x).ofLp (i, l) ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
      intro m i l
      have h1 : (fun x ↦ (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) F)
            (T - (k : ℝ) * (T / N)) x).ofLp (i, l) ^ 2) =
          fun x ↦ heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ))
              (coordSchwartz F i l)) (T - (k : ℝ) * (T / N)) x *
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ))
              (coordSchwartz F i l)) (T - (k : ℝ) * (T / N)) x := by
        funext x; rw [sq, heatExt_coord_eq, coordSchwartz_lineDerivOp]
      rw [h1, integral_heatExt_lineDeriv_mul_plancherel (coordSchwartz F i l)
        (coordSchwartz F i l) m m ht_nn]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hinner : (inner ℂ (𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ)
          (𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ)).re =
          ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      change 4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2) *
          (ξ.ofLp m * ξ.ofLp m) * (inner ℂ (𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ)
            (𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ)).re = _
      rw [← sq (ξ.ofLp m), hinner]
    simp_rw [hcoord]
    have hint_term : ∀ m i l : Fin d,
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
            (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2) volume := by
      intro m i l
      have hbd : ∀ ξ : EuclideanSpace ℝ (Fin d),
          ‖(4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2‖ ≤
            4 * Real.pi ^ 2 * (SchwartzMap.seminorm ℝ 2 0) (𝓕 (coordSchwartzℂ F i l)) *
              ‖𝓕 (coordSchwartzℂ F i l) ξ‖ := fun ξ ↦ by
        have hexp : Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ 8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2 := by positivity
            linarith)
        have hcoord_sq : ξ.ofLp m ^ 2 ≤ ‖ξ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (ξ.ofLp j)) (Finset.mem_univ m)
        have hdec := SchwartzMap.le_seminorm ℝ 2 0 (𝓕 (coordSchwartzℂ F i l)) ξ
        rw [norm_iteratedFDeriv_zero] at hdec
        rw [Real.norm_of_nonneg (by positivity)]
        change 4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - ↑k * (T / ↑N)) * ‖ξ‖ ^ 2) *
            ξ.ofLp m ^ 2 * ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖ ^ 2 ≤ _
        calc 4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - ↑k * (T / ↑N)) * ‖ξ‖ ^ 2) *
              ξ.ofLp m ^ 2 * ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖ ^ 2
            ≤ 4 * Real.pi ^ 2 * 1 * ‖ξ‖ ^ 2 * ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖ ^ 2 := by gcongr
          _ = 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖) *
                ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖ := by rw [sq]; ring
          _ ≤ _ := by gcongr
      refine (((𝓕 (coordSchwartzℂ F i l)).integrable.norm).const_mul _).mono'
        (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall hbd)
      exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.pow 2)))).mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) m).pow 2)).mul
        ((𝓕 (coordSchwartzℂ F i l)).continuous.norm.pow 2))
    have hint_il : ∀ i l : Fin d,
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
            Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
            ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2) volume := fun i l ↦ by
      have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2) =
          fun ξ ↦ ∑ m : Fin d,
            (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
        funext ξ
        have hsum_sq : ∑ m : Fin d, ξ.ofLp m ^ 2 = ‖ξ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]; ring
      rw [heq]; exact integrable_finsetSum Finset.univ fun m _ ↦ hint_term m i l
    have hsum_il : ∀ i l : Fin d,
        ∑ m : Fin d, ∫ ξ : EuclideanSpace ℝ (Fin d),
            (4 * Real.pi ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := fun i l ↦ by
      rw [← integral_finsetSum _ fun m _ ↦ hint_term m i l]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hsum_sq : ∑ m : Fin d, ξ.ofLp m ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]; ring
    have hpull : (∑ i : Fin d, ∑ l : Fin d, ∫ ξ : EuclideanSpace ℝ (Fin d),
          (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
            Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
            ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2) =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
            Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
            ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
      have h1 : ∀ i : Fin d, ∑ l : Fin d, ∫ ξ : EuclideanSpace ℝ (Fin d),
            (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin d), ∑ l : Fin d,
            (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 :=
        fun i ↦ (integral_finsetSum _ fun l _ ↦ hint_il i l).symm
      simp_rw [h1]
      rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hint_il i l]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp_rw [← Finset.mul_sum]
    have hcomm_sum : ∑ m : Fin d, ∑ i : Fin d, ∑ l : Fin d,
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 =
        ∑ i : Fin d, ∑ l : Fin d, ∑ m : Fin d,
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    calc 2 * (T / N) * ∑ m : Fin d, ∑ i : Fin d, ∑ l : Fin d,
            ∫ ξ : EuclideanSpace ℝ (Fin d),
              (4 * Real.pi ^ 2 *
                Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
                (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2
        = 2 * (T / N) * ∑ i : Fin d, ∑ l : Fin d, ∑ m : Fin d,
            ∫ ξ : EuclideanSpace ℝ (Fin d),
              (4 * Real.pi ^ 2 *
                Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
                (ξ.ofLp m ^ 2) * ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by rw [hcomm_sum]
      _ = 2 * (T / N) * ∫ ξ : EuclideanSpace ℝ (Fin d),
            (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
          simp_rw [hsum_il, hpull]
      _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
            (8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
  rw [Finset.sum_congr rfl hplanch]
  have hint_k : ∀ k ∈ Finset.range N,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2 *
          Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
          ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2) volume := by
    intro k hk
    have hk_le : (k : ℝ) * (T / N) ≤ T := by
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      exact (mul_le_mul_of_nonneg_right hk' (by positivity)).trans_eq (by field_simp [hN0])
    have hbd : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖(8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2 *
            Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
            ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2‖ ≤
          8 * Real.pi ^ 2 * (T / N) * ∑ i : Fin d, ∑ l : Fin d,
            (SchwartzMap.seminorm ℝ 2 0) (𝓕 (coordSchwartzℂ F i l)) *
              ‖𝓕 (coordSchwartzℂ F i l) ξ‖ := fun ξ ↦ by
      have hexp : Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ 8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk_le)) (sq_nonneg _)
          linarith)
      rw [Real.norm_of_nonneg (by positivity)]
      calc (8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2 *
              Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)) *
              ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2
          ≤ (8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2 * 1) *
              ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by gcongr
        _ = 8 * Real.pi ^ 2 * (T / N) * ∑ i : Fin d, ∑ l : Fin d,
              (‖ξ‖ ^ 2 * ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖) * ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖ := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            change (8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2 * 1) *
              ‖(𝓕 (coordSchwartzℂ F i l)) ξ‖ ^ 2 = _
            rw [mul_one, sq]; ring
        _ ≤ _ := by
            gcongr with i _ l _
            have hle := SchwartzMap.le_seminorm ℝ 2 0 (𝓕 (coordSchwartzℂ F i l)) ξ
            rwa [norm_iteratedFDeriv_zero] at hle
    refine ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      ((𝓕 (coordSchwartzℂ F i l)).integrable.norm).const_mul _).const_mul _).mono'
      (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall hbd)
    exact (((continuous_const.mul (continuous_norm.pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))).mul
      (continuous_multiset_sum Finset.univ.val fun i _ ↦
        continuous_multiset_sum Finset.univ.val fun l _ ↦
          (𝓕 (coordSchwartzℂ F i l)).continuous.norm.pow 2))
  rw [← integral_finsetSum _ hint_k]
  have hF_planch : ∫ x : EuclideanSpace ℝ (Fin d), ‖F x‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ∑ l : Fin d, ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin d), ‖F x‖ ^ 2 =
        ∑ i : Fin d, ∑ l : Fin d, coordSchwartz F i l x * coordSchwartz F i l x := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [coordSchwartz_apply, Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hnorm]
    have hx_int : ∀ i l : Fin d,
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          coordSchwartz F i l x * coordSchwartz F i l x) volume := fun i l ↦ by
      simpa [sq] using ((coordSchwartz F i l).memLp 2 (by norm_num)).integrable_sq
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      hx_int i l]
    simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hx_int _ l]
    have hpl : ∀ i l : Fin d,
        ∫ x : EuclideanSpace ℝ (Fin d), coordSchwartz F i l x * coordSchwartz F i l x =
          ∫ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 := by
      intro i l
      let u := ((coordSchwartzℂ F i l).memLp 2 (by norm_num)).toLp ⇑(coordSchwartzℂ F i l)
      have h1 : ∫ x : EuclideanSpace ℝ (Fin d), coordSchwartz F i l x * coordSchwartz F i l x =
          (inner ℂ u u).re := by
        rw [MeasureTheory.L2.inner_def]
        have hae : (fun x ↦ inner ℂ (u x) (u x)) =ᵐ[volume]
            fun x ↦ ((coordSchwartz F i l x * coordSchwartz F i l x : ℝ) : ℂ) := by
          filter_upwards [((coordSchwartzℂ F i l).memLp 2 (by norm_num)).coeFn_toLp] with x hx
          rw [hx, coordSchwartzℂ_apply, coordSchwartz_apply, RCLike.inner_apply]
          simp [Complex.conj_ofReal]
        change _ = RCLike.re (∫ a, inner ℂ (u a) (u a))
        rw [← integral_re (L2.integrable_inner u u)]
        refine (integral_congr_ae (hae.mono fun x hx ↦ ?_)).symm
        dsimp only at hx; rw [hx]; simp
      let Fu : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 u
      have hiso :=
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).inner_map_map u u
      change inner ℂ Fu Fu = inner ℂ u u at hiso
      rw [h1, ← hiso, MeasureTheory.L2.inner_def]
      have hae2 : (fun ξ ↦ inner ℂ (Fu ξ) (Fu ξ)) =ᵐ[volume]
          fun ξ ↦ (‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 : ℂ) := by
        filter_upwards [(coordSchwartzℂ F i l).integrable.coeFn_fourier_toLp
          ((coordSchwartzℂ F i l).memLp 2 (by norm_num))] with ξ hξ
        dsimp only [Fu, u] at hξ ⊢
        rw [hξ, inner_self_eq_norm_sq_to_K]; norm_cast
      change RCLike.re (∫ ξ, inner ℂ (Fu ξ) (Fu ξ)) = _
      rw [← integral_re (L2.integrable_inner Fu Fu)]
      refine integral_congr_ae (hae2.mono fun ξ hξ ↦ ?_)
      dsimp only at hξ ⊢; rw [hξ]; norm_cast
    simp_rw [hpl]
    have h_int : ∀ i l : Fin d,
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2) volume := fun i l ↦ by
      let g := 𝓕 (coordSchwartzℂ F i l)
      have hg : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) volume :=
        (g.memLp 2 (by norm_num)).norm.integrable_sq
      exact hg
    have h1 : ∀ i : Fin d, ∑ l : Fin d, ∫ ξ : EuclideanSpace ℝ (Fin d),
          ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin d), ∑ l : Fin d,
          ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2 :=
      fun i ↦ (integral_finsetSum _ fun l _ ↦ h_int i l).symm
    simp_rw [h1]
    exact (integral_finsetSum _ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ h_int i l).symm
  rw [hF_planch]
  have h_int_rhs : ∀ i l : Fin d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖𝓕 (coordSchwartzℂ F i l : _ → ℂ) ξ‖ ^ 2) volume := fun i l ↦ by
    let g := 𝓕 (coordSchwartzℂ F i l)
    have hg : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) volume :=
      (g.memLp 2 (by norm_num)).norm.integrable_sq
    exact hg
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      by positivity)
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      h_int_rhs i l)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp_rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _) ?_
  set a : ℝ := 8 * Real.pi ^ 2 * (T / N) * ‖ξ‖ ^ 2
  have htel : ∀ k ∈ Finset.range N,
      a * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2) ≤
        Real.exp (-((N - k - 1 : ℕ) : ℝ) * a) - Real.exp (-((N - k : ℕ) : ℝ) * a) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hexp_eq : -8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2 =
        -((N - k : ℕ) : ℝ) * a := by
      have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := by rw [Nat.cast_sub hk_lt.le]
      rw [hcast]; dsimp [a]; field_simp [hN0]
    rw [hexp_eq]
    have hsplit : -((N - k : ℕ) : ℝ) * a = -a + -((N - k - 1 : ℕ) : ℝ) * a := by
      have h1 : ((N - k : ℕ) : ℝ) = ((N - k - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ N - k)).symm
      rw [h1]; ring
    have ha_le : a * Real.exp (-a) ≤ 1 - Real.exp (-a) := by
      have h := Real.add_one_le_exp a
      have h1 : a * Real.exp (-a) ≤ (Real.exp a - 1) * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos (-a)).le
      rwa [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    calc a * Real.exp (-((N - k : ℕ) : ℝ) * a)
        = (a * Real.exp (-a)) * Real.exp (-((N - k - 1 : ℕ) : ℝ) * a) := by
          rw [hsplit, Real.exp_add]; ring
      _ ≤ (1 - Real.exp (-a)) * Real.exp (-((N - k - 1 : ℕ) : ℝ) * a) :=
          mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le
      _ = Real.exp (-((N - k - 1 : ℕ) : ℝ) * a) - Real.exp (-((N - k : ℕ) : ℝ) * a) := by
          rw [sub_mul, one_mul, hsplit, Real.exp_add]
  calc ∑ k ∈ Finset.range N, a * Real.exp (-8 * Real.pi ^ 2 * (T - (k : ℝ) * (T / N)) * ‖ξ‖ ^ 2)
      ≤ ∑ k ∈ Finset.range N,
          (Real.exp (-((N - k - 1 : ℕ) : ℝ) * a) - Real.exp (-((N - k : ℕ) : ℝ) * a)) :=
        Finset.sum_le_sum htel
    _ = ∑ j ∈ Finset.range N,
          (Real.exp (-(j : ℝ) * a) - Real.exp (-((j + 1 : ℕ) : ℝ) * a)) := by
        rw [← Finset.sum_range_reflect (fun k ↦ Real.exp (-((N - k - 1 : ℕ) : ℝ) * a) -
          Real.exp (-((N - k : ℕ) : ℝ) * a)) N]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < N := Finset.mem_range.mp hj
        have h1 : N - (N - 1 - j) - 1 = j := by omega
        have h2 : N - (N - 1 - j) = j + 1 := by omega
        rw [h1, h2]
    _ = Real.exp (-(0 : ℝ) * a) - Real.exp (-(N : ℝ) * a) := by
        simpa using Finset.sum_range_sub' (fun j : ℕ ↦ Real.exp (-(j : ℝ) * a)) N
    _ ≤ 1 := by simp only [neg_zero, zero_mul,
      Real.exp_zero]; linarith [Real.exp_pos (-(N : ℝ) * a)]

end PaperLib.HarmonicAnalysis

end

end
