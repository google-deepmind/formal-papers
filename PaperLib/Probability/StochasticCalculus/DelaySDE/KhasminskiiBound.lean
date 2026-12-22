module

public import PaperLib.Probability.StochasticCalculus.DelaySDE.Basic
public import PaperLib.Probability.StochasticCalculus.DelaySDE.LocalLipschitz
public import Mathlib.Probability.Process.Stopping

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped `L²` Grönwall Bounds for Khasminskii Delay SDEs

This module introduces the Khasminskii linear-growth condition for multidimensional stochastic
differential delay equations (SDDEs) in `EuclideanSpace ℝ d` and establishes the localized `L²(P)`
Grönwall moment bound for any strong solution stopped at a ball-bounded stopping time `τR`.

## Main declarations

* `ProbabilityTheory.HasKhasminskiiDelayGrowth`,
  `ProbabilityTheory.hasKhasminskiiDelayGrowth_iff`
* `ProbabilityTheory.stopped_isMultiBrownianDelaySDESolution_integral_sq_le_of_khasminskii`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section KhasminskiiGrowthDef

variable {d κ : Type*} [Fintype d] [Fintype κ]

/-- Khasminskii linear growth condition for multidimensional delay SDE coefficients `(b, σ)`
with constant `K ≥ 0`: `2⟨x, b(x, y)⟩ + ∑ k, ‖σ(x, y, k)‖² ≤ K (1 + ‖x‖² + ‖y‖²)`. -/
def HasKhasminskiiDelayGrowth (K : ℝ)
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d) : Prop :=
  0 ≤ K ∧ ∀ x y, 2 * ⟪x, b x y⟫_ℝ + ∑ k : κ, ‖σ x y k‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- Definitional `↔` characterization of `HasKhasminskiiDelayGrowth`. -/
@[simp, grind =]
theorem hasKhasminskiiDelayGrowth_iff {K : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d} :
    HasKhasminskiiDelayGrowth K b σ ↔
      0 ≤ K ∧ ∀ x y,
        2 * ⟪x, b x y⟫_ℝ + ∑ k : κ, ‖σ x y k‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  Iff.rfl

end KhasminskiiGrowthDef


private lemma norm_sq_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫_ℝ := by
    ext x; exact (real_inner_self_eq_norm_sq x).symm
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma fderiv_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) :
    fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
  have heq : (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ⟪y, y⟫_ℝ := by
    ext y; exact (real_inner_self_eq_norm_sq y).symm
  have hf : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have heq' : (fun h : E ↦ ⟪x + h, x + h⟫_ℝ - ⟪x, x⟫_ℝ - ((2 : ℝ) • innerSL ℝ x) h) =
        fun h ↦ ‖h‖ ^ 2 := by
      ext h
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left, inner_add_right,
        real_inner_comm h x, real_inner_self_eq_norm_sq]
      ring
    rw [heq', Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  rw [heq, hf.fderiv]
  simp [smul_eq_mul]

private lemma fderiv_fderiv_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) :
    fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v v = 2 * ‖v‖ ^ 2 := by
  let L0 : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun y ↦ (2 : ℝ) • innerSL ℝ y
      map_add' := fun y₁ y₂ ↦ by ext w; simp
      map_smul' := fun c y ↦ by ext w; simp; ring }
  let L : E →L[ℝ] (E →L[ℝ] ℝ) :=
    L0.mkContinuous 2 fun y ↦ by
      dsimp only [L0, LinearMap.coe_mk, AddHom.coe_mk]
      have hn : ‖innerSL ℝ y‖ ≤ ‖y‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y)
        fun w ↦ by simpa [Real.norm_eq_abs, innerSL_apply_apply] using abs_real_inner_le_norm y w
      calc ‖(2 : ℝ) • innerSL ℝ y‖ = 2 * ‖innerSL ℝ y‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 2 * ‖y‖ := mul_le_mul_of_nonneg_left hn (by positivity)
  have heq : fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ L y := by
    ext y w
    change fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2) y w = (2 : ℝ) * ⟪y, w⟫_ℝ
    exact fderiv_norm_sq y w
  rw [heq, L.hasFDerivAt.fderiv]
  change (2 : ℝ) * ⟪v, v⟫_ℝ = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

private lemma continuousOn_runningSup_of_continuousOn {g : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ sSup (g '' Set.Icc 0 t)) (Set.Icc 0 T) := by
  have hunif : UniformContinuousOn g (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hle_diff {u v : ℝ} (hu : u ∈ Set.Icc 0 T) (hv : v ∈ Set.Icc 0 T) (huv : u ≤ v)
      (hvu : v - u < δ) :
      sSup (g '' Set.Icc 0 u) ≤ sSup (g '' Set.Icc 0 v) ∧
        sSup (g '' Set.Icc 0 v) ≤ sSup (g '' Set.Icc 0 u) + ε / 2 := by
    have hbdd_v : BddAbove (g '' Set.Icc 0 v) :=
      (isCompact_Icc.image_of_continuousOn
        (hg.mono (Set.Icc_subset_Icc_right hv.2))).bddAbove
    have hne_u : (g '' Set.Icc 0 u).Nonempty := ⟨g 0, 0, ⟨le_rfl, hu.1⟩, rfl⟩
    refine ⟨csSup_le_csSup hbdd_v hne_u (Set.image_mono (Set.Icc_subset_Icc_right huv)), ?_⟩
    refine csSup_le ⟨g 0, 0, ⟨le_rfl, hv.1⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases le_or_gt r u with hru | hur
    · exact (le_csSup ((isCompact_Icc.image_of_continuousOn
        (hg.mono (Set.Icc_subset_Icc_right hu.2))).bddAbove) ⟨r, ⟨hr.1, hru⟩, rfl⟩).trans
        (le_add_of_nonneg_right (half_pos hε).le)
    · have hd : dist r u < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hur)]
        linarith [hr.2]
      have hgu : |g r - g u| < ε / 2 := by
        simpa only [Real.dist_eq] using hδ_unif r ⟨hr.1, hr.2.trans hv.2⟩ u hu hd
      have hle_su : g u ≤ sSup (g '' Set.Icc 0 u) :=
        le_csSup ((isCompact_Icc.image_of_continuousOn
          (hg.mono (Set.Icc_subset_Icc_right hu.2))).bddAbove) ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩
      linarith [(le_abs_self _).trans hgu.le]
  rcases le_total s t with hst | hts
  · have hd : t - s < δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hdist
    obtain ⟨h1, h2⟩ := hle_diff hs ht hst hd
    rw [abs_lt]; constructor <;> linarith
  · have hd : s - t < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hts)] at hdist
    obtain ⟨h1, h2⟩ := hle_diff ht hs hts hd
    rw [abs_lt]; constructor <;> linarith


/-- **Localized `L²(P)` Grönwall bound for stopped Khasminskii delay SDE solutions**: if `(bW, σW)`
agrees with `(b, σ)` on the closed ball of radius `R > 0`, `X` solves `(bW, σW)`, `X'` is a
continuous `ℱ.ambientNullAugmentation P`-adapted modification of `X`, and `τR` stops before
`X'` exits radius `R` (with `‖ξ ω‖ < R` and `X' 0 ω = ξ ω 0` whenever `0 < τR ω`), then
`E‖stoppedProcess X' τR T‖²` satisfies the explicit Khasminskii Grönwall bound at every `T`. -/
theorem stopped_isMultiBrownianDelaySDESolution_integral_sq_le_of_khasminskii
    {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b bW : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ σW : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hloc : IsLocallyLipschitzDelaySDECoeff b σ)
    {K : ℝ} (hkh : HasKhasminskiiDelayGrowth K b σ)
    {R : ℝ} (hR : 0 < R)
    (heq_b : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → bW x y = b x y)
    (heq_σ : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → σW x y = σ x y)
    {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX : IsMultiBrownianDelaySDESolution hB τf ξ bW σW X)
    (hX'_ad : Adapted (ℱ.ambientNullAugmentation P) X')
    (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hX'_ind : X' ≡ᵐ[P] X)
    (τR : Ω → WithTop ℝ≥0)
    (hτR_st : IsStoppingTime (ℱ.ambientNullAugmentation P) τR)
    (hτR_zero : ∀ ω, (0 : WithTop ℝ≥0) < τR ω →
      ‖ξ ω‖ < R ∧ X' 0 ω = ξ ω (clampDelayTime τ 0))
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω →
      ‖X' s ω‖ ≤ R) :
    ∀ T : ℝ≥0, ∫ ω, ‖MeasureTheory.stoppedProcess X' τR T ω‖ ^ 2 ∂P ≤
      (∫ ω, ‖ξ ω‖ ^ 2 ∂P + K * (T : ℝ) * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P)) *
        Real.exp (2 * K * (T : ℝ)) := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hle : ℱ ≤ 𝒢 := (Filtration.ambientNullAugmentation P).le_closure ℱ
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  have hξ_meas' : StronglyMeasurable[𝒢 0] ξ := hξ_meas.mono (hle 0)
  let U : ℝ≥0 → Ω → EuclideanSpace ℝ d := MeasureTheory.stoppedProcess X' τR
  have hU_cont (ω : Ω) : Continuous (fun t ↦ U t ω) := continuous_stoppedProcess (hX'_cont ω) τR
  have hU_ad : Adapted 𝒢 U :=
    (StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      (stronglyAdapted_iff_adapted.mpr hX'_ad)
      fun ω t ↦ (hX'_cont ω).continuousAt.continuousWithinAt).stronglyAdapted_stoppedProcess
        hτR_st |>.adapted
  let gate (s : ℝ≥0) (ω : Ω) : Prop := (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω
  have hU_norm_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖U t ω‖ ≤ max ‖ξ ω‖ R := by
    filter_upwards [hX'_ind, hX.zero_ae_eq] with ω hX'ω hX0 t
    by_cases hτ0 : (0 : WithTop ℝ≥0) < τR ω
    · rcases le_total (t : WithTop ℝ≥0) (τR ω) with hle_t | hge_t
      · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
        · dsimp only [U]
          rw [stoppedProcess_eq_of_le (zero_le.trans_lt hτ0 |>.le), (hτR_zero ω hτ0).2]
          exact ((ξ ω).norm_coe_le_norm _).trans (le_max_left _ _)
        · dsimp only [U]
          rw [stoppedProcess_eq_of_le hle_t]
          exact (hτR_bd ω t (WithTop.coe_lt_coe.mpr ht0) hle_t).trans (le_max_right _ _)
      · have htop_ne : τR ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hge_t
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp htop_ne
        dsimp only [U]
        rw [stoppedProcess_eq_of_ge hge_t, ← hu,
          show (u : WithTop ℝ≥0).untopA = u from WithTop.untopD_coe _ _]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
        · rw [(hτR_zero ω hτ0).2]
          exact ((ξ ω).norm_coe_le_norm _).trans (le_max_left _ _)
        · exact (hτR_bd ω u (WithTop.coe_lt_coe.mpr hu0) (hu ▸ le_rfl)).trans (le_max_right _ _)
    · have hτ_eq0 : τR ω = 0 := le_antisymm (not_lt.mp hτ0) zero_le
      dsimp only [U]
      rw [stoppedProcess_eq_of_ge (hτ_eq0 ▸ WithTop.coe_le_coe.mpr zero_le), hτ_eq0]
      change ‖X' ((0 : ℝ≥0) : WithTop ℝ≥0).untopA ω‖ ≤ _
      rw [show ((0 : ℝ≥0) : WithTop ℝ≥0).untopA = 0 from WithTop.untopD_coe _ _, hX'ω 0, hX0]
      exact ((ξ ω).norm_coe_le_norm _).trans (le_max_left _ _)
  obtain ⟨L_R, hLR0, hLR⟩ := (isLocallyLipschitzDelaySDECoeff_iff.mp hloc) R hR
  let M_R : ℝ := ‖b 0 0‖ + 2 * (∑ k : κ, ‖σ 0 0 k‖) + 4 * L_R * R
  have hMR_nn : 0 ≤ M_R := by
    have h0 : (0 : ℝ) ≤ ‖b 0 0‖ := norm_nonneg _
    have h1 : (0 : ℝ) ≤ ∑ k : κ, ‖σ 0 0 k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : (0 : ℝ) ≤ 4 * L_R * R := by nlinarith
    dsimp only [M_R]; linarith
  have hb_bd (x y : EuclideanSpace ℝ d) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖b x y‖ ≤ M_R := by
    have h0 : ‖(0 : EuclideanSpace ℝ d)‖ ≤ R := by rw [norm_zero]; exact hR.le
    have h1 := (hLR x y 0 0 hx hy h0 h0).1
    simp only [sub_zero] at h1
    have h2 : ‖b x y‖ ≤ ‖b x y - b 0 0‖ + ‖b 0 0‖ := by
      simpa using norm_add_le (b x y - b 0 0) (b 0 0)
    have hsum_s : (0 : ℝ) ≤ ∑ k : κ, ‖σ 0 0 k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hlr_nn : 0 ≤ L_R * R := mul_nonneg hLR0 hR.le
    dsimp only [M_R]; nlinarith
  have hσ_bd (k : κ) (x y : EuclideanSpace ℝ d) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖σ x y k‖ ≤ M_R := by
    have h0 : ‖(0 : EuclideanSpace ℝ d)‖ ≤ R := by rw [norm_zero]; exact hR.le
    have h1 := (hLR x y 0 0 hx hy h0 h0).2
    simp only [sub_zero] at h1
    have hk2 : ‖σ x y k - σ 0 0 k‖ ^ 2 ≤ (2 * L_R * R) ^ 2 := by
      have hs := (Finset.single_le_sum (f := fun k' ↦ ‖σ x y k' - σ 0 0 k'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans h1
      refine hs.trans (pow_le_pow_left₀
        (mul_nonneg hLR0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by nlinarith) 2)
    have hdif : ‖σ x y k - σ 0 0 k‖ ≤ 2 * L_R * R := by
      rw [← abs_of_nonneg (norm_nonneg (σ x y k - σ 0 0 k)),
        ← abs_of_nonneg (by nlinarith : 0 ≤ 2 * L_R * R)]
      exact sq_le_sq.mp hk2
    have htri : ‖σ x y k‖ ≤ ‖σ x y k - σ 0 0 k‖ + ‖σ 0 0 k‖ := by
      simpa using norm_add_le (σ x y k - σ 0 0 k) (σ 0 0 k)
    have hk0 : ‖σ 0 0 k‖ ≤ ∑ k' : κ, ‖σ 0 0 k'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    have hb_nn : 0 ≤ ‖b 0 0‖ := norm_nonneg _
    have hS_nn : 0 ≤ ∑ k' : κ, ‖σ 0 0 k'‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hlr_nn : 0 ≤ L_R * R := mul_nonneg hLR0 hR.le
    dsimp only [M_R]; linarith
  let β_vec (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ d :=
    if gate s ω then b (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) else 0
  let γ_vec (k : κ) (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ d :=
    if gate s ω then σ (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) k else 0
  have hpred_U := isStronglyPredictable_predictableLeftSample fun t ↦ (hU_ad t).stronglyMeasurable
  have hpred_D := isStronglyPredictable_delayPredictableSample hτf_meas hτf_nonneg hξ_meas' hU_ad
  have hgate_mem (s : ℝ≥0) (ω : Ω) (hg : gate s ω) :
      ‖predictableLeftSample U s ω‖ ≤ R ∧ ‖delayPredictableSample τf ξ U s ω‖ ≤ R := by
    have hτ0 : (0 : WithTop ℝ≥0) < τR ω := hg.1.trans_le hg.2
    have hξ_lt := (hτR_zero ω hτ0).1
    have hU_bd : ∀ u ≤ s, ‖U u ω‖ ≤ R := fun u hu ↦ by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
      · dsimp only [U]
        rw [stoppedProcess_eq_of_le (zero_le.trans_lt hτ0 |>.le), (hτR_zero ω hτ0).2]
        exact ((ξ ω).norm_coe_le_norm _).trans hξ_lt.le
      · dsimp only [U]
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hu).trans hg.2)]
        exact hτR_bd ω u (WithTop.coe_lt_coe.mpr hu0) ((WithTop.coe_le_coe.mpr hu).trans hg.2)
    refine ⟨?_, ?_⟩
    · rw [predictableLeftSample_eq_of_continuous (hU_cont ω) s]; exact hU_bd s le_rfl
    · rw [delayPredictableSample_eq_of_continuous (hU_cont ω) s]
      exact norm_extendedDelayPath_le hξ_lt.le hU_bd (sub_le_self _ (hτf_nonneg s))
  have hβ_bi (j : d) : BrownianIntegrable 𝒢 P (fun s ω ↦ (β_vec s ω).ofLp j) := by
    have hcomp : IsStronglyPredictable 𝒢 (fun s ω ↦
        (b (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω)).ofLp j) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      exact ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp
        hloc.continuous_drift).stronglyMeasurable.comp_measurable
        (hpred_U.measurable.prodMk hpred_D.measurable)
    have hite : IsStronglyPredictable 𝒢 (fun s ω ↦ (β_vec s ω).ofLp j) := by
      have heq : (fun s ω ↦ (β_vec s ω).ofLp j) = fun (s : ℝ≥0) (ω : Ω) ↦
          if (fun _ : Ω ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) ω < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
            (b (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω)).ofLp j
          else 0 := by
        funext s ω; dsimp only [β_vec]
        by_cases hg : gate s ω
        · rw [ite_eq_left hg, ite_eq_left (by simpa [gate] using hg)]
        · rw [ite_eq_right hg, ite_eq_right (by simpa [gate] using hg), PiLp.zero_apply]
      rw [heq]
      exact hcomp.ite_Ioc (isStoppingTime_const 𝒢 0) hτR_st
    refine ⟨hite, fun S ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hite.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      M_R (.of_forall fun p ↦ ?_)
    dsimp only [β_vec, Function.uncurry]
    by_cases hg : gate p.1 p.2
    · rw [ite_eq_left hg, Real.norm_eq_abs]
      have hm := hgate_mem p.1 p.2 hg
      exact (PiLp.norm_apply_le _ j).trans (hb_bd _ _ hm.1 hm.2)
    · rw [ite_eq_right hg, PiLp.zero_apply, norm_zero]; exact hMR_nn
  have hγ_bi (k : κ) (j : d) : BrownianIntegrable 𝒢 P (fun s ω ↦ (γ_vec k s ω).ofLp j) := by
    have hcomp : IsStronglyPredictable 𝒢 (fun s ω ↦
        (σ (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) k).ofLp j) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      exact ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp
        (hloc.continuous_diffusion k)).stronglyMeasurable.comp_measurable
        (hpred_U.measurable.prodMk hpred_D.measurable)
    have hite : IsStronglyPredictable 𝒢 (fun s ω ↦ (γ_vec k s ω).ofLp j) := by
      have heq : (fun s ω ↦ (γ_vec k s ω).ofLp j) = fun (s : ℝ≥0) (ω : Ω) ↦
          if (fun _ : Ω ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) ω < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
            (σ (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) k).ofLp j
          else 0 := by
        funext s ω; dsimp only [γ_vec]
        by_cases hg : gate s ω
        · rw [ite_eq_left hg, ite_eq_left (by simpa [gate] using hg)]
        · rw [ite_eq_right hg, ite_eq_right (by simpa [gate] using hg), PiLp.zero_apply]
      rw [heq]
      exact hcomp.ite_Ioc (isStoppingTime_const 𝒢 0) hτR_st
    refine ⟨hite, fun S ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hite.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      M_R (.of_forall fun p ↦ ?_)
    dsimp only [γ_vec, Function.uncurry]
    by_cases hg : gate p.1 p.2
    · rw [ite_eq_left hg, Real.norm_eq_abs]
      have hm := hgate_mem p.1 p.2 hg
      exact (PiLp.norm_apply_le _ j).trans (hσ_bd k _ _ hm.1 hm.2)
    · rw [ite_eq_right hg, PiLp.zero_apply, norm_zero]; exact hMR_nn
  have hU_decomp (j : d) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (U t ω).ofLp j = (U 0 ω).ofLp j +
        multiLocalItoIntegral hB' (fun k s ω' ↦ (γ_vec k s ω').ofLp j) t ω +
        ∫ s in Set.Iic t, (β_vec s ω).ofLp j ∂nnvolume := by
    let σX_j : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦
      (σW (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω) k).ofLp j
    have h_lhs_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (U t ω).ofLp j) :=
      .of_forall fun ω ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hU_cont ω)
    have h_rhs_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (U 0 ω).ofLp j +
        multiLocalItoIntegral hB' (fun k s ω' ↦ (γ_vec k s ω').ofLp j) t ω +
        ∫ s in Set.Iic t, (β_vec s ω).ofLp j ∂nnvolume) := by
      filter_upwards [hB'.ae_continuous_multiLocalItoIntegral hcB
          (fun k ↦ (hγ_bi k j).locallyBrownianIntegrable),
        (hβ_bi j).locallyBrownianIntegrable.ae_integrableOn] with ω hcM hint
      have hcI : Continuous (fun t ↦ ∫ s in Set.Iic t, (β_vec s ω).ofLp j ∂nnvolume) := by
        have heq (t : ℝ≥0) : ∫ s in Set.Iic t, (β_vec s ω).ofLp j ∂nnvolume =
            ∫ s in Set.Ioc 0 t, (β_vec s ω).ofLp j ∂nnvolume := by
          rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
        simp_rw [heq]
        exact continuous_integral_Ioc_of_forall_integrable hint
      exact (continuous_const.add hcM).add hcI
    refine (indist_iff_forall_ae_eq h_lhs_cont h_rhs_cont).mpr fun t ↦ ?_
    have hloc_aug (k : κ) :
        (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (σX_j k) ≡ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σX_j k) :=
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
        (hcB k) (hX.locallyBrownianIntegrable k j)
    have hstop_ito :
        MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' σX_j) τR ≡ᵐ[P]
          multiLocalItoIntegral hB'
            (fun k (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τR ω then σX_j k s ω else 0) :=
      hB'.stoppedProcess_multiLocalItoIntegral_indist hcB
        (fun k ↦ locallyBrownianIntegrable_mono hle (hX.locallyBrownianIntegrable k j)) hτR_st
    have hloc_eq (k : κ) : ∀ᵐ ω ∂P,
        (∀ s ∈ Set.Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ τR ω then σX_j k s ω else 0) = (γ_vec k s ω).ofLp j) →
        (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τR ω then σX_j k s ω else 0) t ω =
          (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (fun s ω ↦ (γ_vec k s ω).ofLp j)
            t ω :=
      (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_on_event_ae
        (hcB k) ((locallyBrownianIntegrable_mono hle (hX.locallyBrownianIntegrable k j)).ite_le
          hτR_st) (hγ_bi k j) t
    have hloc_ito (k : κ) :
        (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω ↦ (γ_vec k s ω).ofLp j) t =ᵐ[P]
        (hB'.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω ↦ (γ_vec k s ω).ofLp j) t :=
      ((hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_indist
        (hcB k) (hγ_bi k j)).ae_eq_eval t
    filter_upwards [hX'_ind, hX.zero_ae_eq, hX.ae_eq_decomp j, ae_all_iff.mpr hloc_aug, hstop_ito,
      ae_all_iff.mpr hloc_eq, ae_all_iff.mpr hloc_ito]
      with ω hX'ω hX0 hdecω haugω hstopω hlocω hitoω
    have hcXω : Continuous (fun u ↦ X u ω) := (hX'_cont ω).congr fun u ↦ hX'ω u
    have hU0 : U 0 ω = ξ ω (clampDelayTime τ 0) := by
      dsimp only [U]
      rw [stoppedProcess_eq_of_le (zero_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τR ω)]
      exact (hX'ω 0).trans hX0
    have hmin_r : ∃ r : ℝ≥0, r ≤ t ∧ (r : WithTop ℝ≥0) ≤ τR ω ∧
        min (t : WithTop ℝ≥0) (τR ω) = r := by
      cases hτ : τR ω with
      | top => exact ⟨t, le_rfl, le_top, min_eq_left le_top⟩
      | coe u => exact ⟨min t u, min_le_left _ _, WithTop.coe_le_coe.mpr (min_le_right _ _),
          by simp⟩
    obtain ⟨r, hrt, hrτ, hmin⟩ := hmin_r
    have hUt : U t ω = X r ω := by
      dsimp only [U, stoppedProcess]; rw [hmin]; exact hX'ω r
    have hsam_eq (s : ℝ≥0) (hg : gate s ω) :
        ‖X s ω‖ ≤ R ∧ ‖extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s)‖ ≤ R ∧
          predictableLeftSample X s ω = predictableLeftSample U s ω ∧
          delayPredictableSample τf ξ X s ω = delayPredictableSample τf ξ U s ω := by
      have hτ0 : (0 : WithTop ℝ≥0) < τR ω := hg.1.trans_le hg.2
      have hξ_lt := (hτR_zero ω hτ0).1
      have hX_bd : ∀ u ≤ s, ‖X u ω‖ ≤ R := fun u hu ↦ by
        rw [← hX'ω u]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
        · rw [(hτR_zero ω hτ0).2]; exact ((ξ ω).norm_coe_le_norm _).trans hξ_lt.le
        · exact hτR_bd ω u (WithTop.coe_lt_coe.mpr hu0) ((WithTop.coe_le_coe.mpr hu).trans hg.2)
      have hXs_eq : X s ω = U s ω := by
        dsimp only [U]; rw [stoppedProcess_eq_of_le hg.2, hX'ω s]
      have hD_eq : extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s) =
          extendedDelayPath (ξ ω) (fun u ↦ U u ω) ((s : ℝ) - τf s) := by
        by_cases hs0 : (s : ℝ) - τf s ≤ 0
        · rw [extendedDelayPath_of_nonpos _ _ hs0, extendedDelayPath_of_nonpos _ _ hs0]
        · rw [extendedDelayPath_of_pos _ _ (lt_of_not_ge hs0),
            extendedDelayPath_of_pos _ _ (lt_of_not_ge hs0)]
          have hr_le : ((s : ℝ) - τf s).toNNReal ≤ s :=
            Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s])
          dsimp only [U]
          rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans hg.2), hX'ω _]
      refine ⟨hX_bd s le_rfl,
        norm_extendedDelayPath_le hξ_lt.le hX_bd (sub_le_self _ (hτf_nonneg s)),
        ?_, ?_⟩
      · rw [predictableLeftSample_eq_of_continuous hcXω,
          predictableLeftSample_eq_of_continuous (hU_cont ω), hXs_eq]
      · rw [delayPredictableSample_eq_of_continuous hcXω,
          delayPredictableSample_eq_of_continuous (hU_cont ω), hD_eq]
    have hI_stop : multiLocalItoIntegral hB σX_j r ω = multiLocalItoIntegral hB' σX_j r ω := by
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (haugω k r).symm
    have hI_eq : multiLocalItoIntegral hB' σX_j r ω =
        multiLocalItoIntegral hB' (fun k s ω' ↦ (γ_vec k s ω').ofLp j) t ω := by
      have hs1 : stoppedProcess (multiLocalItoIntegral hB' σX_j) τR t ω =
          multiLocalItoIntegral hB' σX_j r ω := by
        dsimp only [stoppedProcess]; rw [hmin]; rfl
      rw [← hs1, hstopω t]
      simp only [multiLocalItoIntegral_apply]
      refine Finset.sum_congr rfl fun k _ ↦ (hlocω k fun s hs ↦ ?_).trans (hitoω k).symm
      by_cases hsτ : (s : WithTop ℝ≥0) ≤ τR ω
      · have hg : gate s ω := ⟨WithTop.coe_lt_coe.mpr hs.1, hsτ⟩
        obtain ⟨_, _, hp_eq, hd_eq⟩ := hsam_eq s hg
        obtain ⟨hp_bd, hd_bd⟩ := hgate_mem s ω hg
        have hp_bd' : ‖predictableLeftSample X s ω‖ ≤ R := hp_eq.symm ▸ hp_bd
        have hd_bd' : ‖delayPredictableSample τf ξ X s ω‖ ≤ R := hd_eq.symm ▸ hd_bd
        simp only [σX_j, γ_vec, ite_eq_left hsτ, ite_eq_left hg]
        rw [heq_σ _ _ hp_bd' hd_bd', hp_eq, hd_eq]
      · have hng : ¬ gate s ω := fun h ↦ hsτ h.2
        simp only [γ_vec, ite_eq_right hsτ, ite_eq_right hng, PiLp.zero_apply]
    have hdrift_eq : ∫ s in Set.Iic r,
        (bW (X s ω) (extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s))).ofLp j ∂nnvolume =
        ∫ s in Set.Iic t, (β_vec s ω).ofLp j ∂nnvolume := by
      have hiic (v : ℝ≥0) (g : ℝ≥0 → ℝ) :
          ∫ s in Set.Iic v, g s ∂nnvolume = ∫ s in Set.Ioc 0 v, g s ∂nnvolume := by
        rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
      rw [hiic r, hiic t, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext s
      by_cases hst : s ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hst]
        by_cases hsτ : (s : WithTop ℝ≥0) ≤ τR ω
        · have hsr : s ≤ r := by
            rw [← WithTop.coe_le_coe, ← hmin]
            exact le_min (WithTop.coe_le_coe.mpr hst.2) hsτ
          rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 r from ⟨hst.1, hsr⟩)]
          have hg : gate s ω := ⟨WithTop.coe_lt_coe.mpr hst.1, hsτ⟩
          obtain ⟨hx_bd, hd_bd, hp_eq, hd_eq⟩ := hsam_eq s hg
          simp only [β_vec, ite_eq_left hg]
          rw [heq_b _ _ hx_bd hd_bd, ← predictableLeftSample_eq_of_continuous hcXω s,
            ← delayPredictableSample_eq_of_continuous hcXω s, hp_eq, hd_eq]
        · have hnr : s ∉ Set.Ioc 0 r := fun hr' ↦ hsτ ((WithTop.coe_le_coe.mpr hr'.2).trans hrτ)
          have hng : ¬ gate s ω := fun h ↦ hsτ h.2
          rw [Set.indicator_of_notMem hnr]; simp only [β_vec, ite_eq_right hng, PiLp.zero_apply]
      · have hnr : s ∉ Set.Ioc 0 r := fun hr' ↦ hst ⟨hr'.1, hr'.2.trans hrt⟩
        rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem hnr]
    rw [hUt, hdecω r, hU0, hI_stop, hI_eq, hdrift_eq]
  intro T
  have hβ_int (j : d) : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ (β_vec s ω).ofLp j) (Set.Iic T) nnvolume := by
    filter_upwards [(hβ_bi j).locallyBrownianIntegrable.ae_integrableOn] with ω hint
    have heq : nnvolume.restrict (Set.Iic T) = nnvolume.restrict (Set.Ioc 0 T) := by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
    change Integrable (fun s ↦ (β_vec s ω).ofLp j) (nnvolume.restrict (Set.Iic T))
    rw [heq]; exact hint T
  have hito := hB'.ito_formula_contDiff_vector hcB norm_sq_contDiff (T := T)
    hU_ad (.of_forall hU_cont) (fun k j ↦ (hγ_bi k j).locallyBrownianIntegrable) hβ_int
    (fun j ↦ (hU_decomp j).mono fun _ h t _ ↦ h t)
  let H_ito (k : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    fderiv ℝ (fun y : EuclideanSpace ℝ d ↦ ‖y‖ ^ 2) (predictableLeftSample U s ω) (γ_vec k s ω)
  have hH_eq (k : κ) (s : ℝ≥0) (ω : Ω) :
      H_ito k s ω = 2 * ∑ j : d, (predictableLeftSample U s ω).ofLp j * (γ_vec k s ω).ofLp j := by
    dsimp only [H_ito]
    rw [fderiv_norm_sq, PiLp.inner_apply]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hH_bi (k : κ) : BrownianIntegrable 𝒢 P (H_ito k) := by
    have hsm : IsStronglyPredictable 𝒢 (H_ito k) := by
      have hfn : H_ito k = fun s ω ↦
          2 * ∑ j : d, (predictableLeftSample U s ω).ofLp j * (γ_vec k s ω).ofLp j := by
        ext s ω; exact hH_eq k s ω
      rw [hfn]
      let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      refine stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ?_ )
      exact ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp_stronglyMeasurable hpred_U).mul
        (hγ_bi k j).isStronglyPredictable
    refine ⟨hsm, fun S ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hsm.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      (2 * R * M_R) (.of_forall fun p ↦ ?_)
    dsimp only [H_ito, Function.uncurry]
    rw [fderiv_norm_sq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hg : gate p.1 p.2
    · have hm := (hgate_mem p.1 p.2 hg).1
      have hγ_bd : ‖γ_vec k p.1 p.2‖ ≤ M_R := by
        dsimp only [γ_vec]; rw [ite_eq_left hg]
        have hm2 := hgate_mem p.1 p.2 hg
        exact hσ_bd k _ _ hm2.1 hm2.2
      calc 2 * |⟪predictableLeftSample U p.1 p.2, γ_vec k p.1 p.2⟫_ℝ|
          ≤ 2 * (‖predictableLeftSample U p.1 p.2‖ * ‖γ_vec k p.1 p.2‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ 2 * (R * M_R) := mul_le_mul_of_nonneg_left
            (mul_le_mul hm hγ_bd (norm_nonneg _) hR.le) (by norm_num)
        _ = 2 * R * M_R := by ring
    · have h0 : γ_vec k p.1 p.2 = 0 := by dsimp only [γ_vec]; exact ite_eq_right hg
      rw [h0, inner_zero_right, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hR.le) hMR_nn
  have hM_zero (u : ℝ≥0) : ∫ ω, multiLocalItoIntegral hB' H_ito u ω ∂P = 0 := by
    have hloc_ind : multiLocalItoIntegral hB' H_ito u =ᵐ[P] indepMultiIto hB' H_ito u := by
      filter_upwards [ae_all_iff.mpr fun k ↦
        ((hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_indist
          (hcB k) (hH_bi k)).ae_eq_eval u] with ω hω
      simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hω k
    rw [integral_congr_ae hloc_ind]
    exact hB'.integral_indepMultiIto_eq_zero hcB hH_bi u
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hξ_lp.aestronglyMeasurable).mp hξ_lp
  have hU_sq_bd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖U t ω‖ ^ 2 ≤ ‖ξ ω‖ ^ 2 + R ^ 2 := by
    filter_upwards [hU_norm_ae] with ω hω t
    have hle_max : ‖U t ω‖ ^ 2 ≤ (max ‖ξ ω‖ R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
    have hmax_sq : (max ‖ξ ω‖ R) ^ 2 ≤ ‖ξ ω‖ ^ 2 + R ^ 2 := by
      rcases le_total ‖ξ ω‖ R with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖ξ ω‖]
      · rw [max_eq_left h]; linarith [sq_nonneg R]
    exact hle_max.trans hmax_sq
  have hU_int (u : ℝ≥0) : Integrable (fun ω ↦ ‖U u ω‖ ^ 2) P := by
    have hm : StronglyMeasurable (U u) := ((hU_ad u).mono (𝒢.le u) le_rfl).stronglyMeasurable
    refine (hξ_sq_int.add (integrable_const (R ^ 2))).mono (hm.norm.pow 2).aestronglyMeasurable
      (hU_sq_bd.mono fun ω hω ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg R))]
    exact hω u
  have hU0_sq : ∫ ω, ‖U 0 ω‖ ^ 2 ∂P ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := by
    refine integral_mono_ae (hU_int 0) hξ_sq_int ?_
    filter_upwards [hX'_ind, hX.zero_ae_eq] with ω hX'ω hX0
    have hU0 : U 0 ω = ξ ω (clampDelayTime τ 0) := by
      dsimp only [U]
      rw [stoppedProcess_eq_of_le (zero_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τR ω)]
      exact (hX'ω 0).trans hX0
    rw [hU0]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ξ ω).norm_coe_le_norm _) 2
  let φ (r : ℝ) : ℝ := ∫ ω, ‖U r.toNNReal ω‖ ^ 2 ∂P
  have hφ_cont : Continuous φ := by
    refine continuous_of_dominated (bound := fun ω ↦ ‖ξ ω‖ ^ 2 + R ^ 2)
      (fun r ↦
        (((hU_ad r.toNNReal).mono (𝒢.le _)
          le_rfl).stronglyMeasurable.norm.pow 2).aestronglyMeasurable)
      (fun r ↦ hU_sq_bd.mono fun ω hω ↦ ?_)
      (hξ_sq_int.add (integrable_const (R ^ 2)))
      (.of_forall fun ω ↦ ((hU_cont ω).comp continuous_real_toNNReal).norm.pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω r.toNNReal
  let ψ (r : ℝ) : ℝ := sSup (φ '' Set.Icc 0 r)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 (T : ℝ)) :=
    continuousOn_runningSup_of_continuousOn T.coe_nonneg hφ_cont.continuousOn
  have hψ_bdd (r : ℝ) : BddAbove (φ '' Set.Icc 0 r) :=
    (isCompact_Icc.image_of_continuousOn hφ_cont.continuousOn).bddAbove
  have hψ_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ψ r :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans
      (le_csSup (hψ_bdd r) ⟨0, ⟨le_rfl, hr⟩, rfl⟩)
  let D_drift (s : ℝ≥0) (ω : Ω) : ℝ := 2 * ⟪U s ω, β_vec s ω⟫_ℝ + ∑ k : κ, ‖γ_vec k s ω‖ ^ 2
  let G_kh (s : ℝ≥0) (ω : Ω) : ℝ :=
    K * (1 + ‖U s ω‖ ^ 2 + ‖delayPredictableSample τf ξ U s ω‖ ^ 2)
  have hD_le (s : ℝ≥0) (ω : Ω) : D_drift s ω ≤ G_kh s ω := by
    dsimp only [D_drift, G_kh]
    by_cases hg : gate s ω
    · simp only [β_vec, γ_vec, ite_eq_left hg, predictableLeftSample_eq_of_continuous (hU_cont ω) s]
      exact hkh.2 _ _
    · simp only [β_vec, γ_vec, ite_eq_right hg, inner_zero_right, mul_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
      exact mul_nonneg hkh.1 (by positivity)
  have hU_prod_sm :
      StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod mΩ] (Function.uncurry U) := by
    have heq : Function.uncurry U = Function.uncurry (predictableLeftSample U) := by
      funext ⟨s, ω⟩; exact (predictableLeftSample_eq_of_continuous (hU_cont ω) s).symm
    rw [heq]; exact hpred_U.mono 𝒢.predictable_le_prod
  have hD_prod_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod mΩ]
      (Function.uncurry (delayPredictableSample τf ξ U)) :=
    hpred_D.mono 𝒢.predictable_le_prod
  have hgronwall (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      ψ t ≤ (∫ ω, ‖ξ ω‖ ^ 2 ∂P + K * (T : ℝ) * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P)) +
        (2 * K) * ∫ s in (0 : ℝ)..t, ψ s := by
    refine csSup_le ⟨φ 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    let u₀ : ℝ≥0 := u.toNNReal
    have hu₀T : u₀ ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)
    have hfin_u₀ : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 u₀)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    let μ_u := (nnvolume.restrict (Set.Ioc 0 u₀)).prod P
    have hD_prod_int : Integrable (Function.uncurry D_drift) μ_u := by
      have hβ_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod mΩ]
          (Function.uncurry β_vec) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod mΩ
        have heq : Function.uncurry β_vec = fun p : ℝ≥0 × Ω ↦
            WithLp.toLp 2 (fun j : d ↦ (β_vec p.1 p.2).ofLp j) := by
          ext ⟨s, ω⟩ j; rfl
        rw [heq]
        exact (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).stronglyMeasurable.comp_measurable
          (measurable_pi_iff.mpr fun j ↦
            ((hβ_bi j).isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable)
      have hγ_sm (k : κ) : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod mΩ]
          (Function.uncurry (γ_vec k)) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod mΩ
        have heq : Function.uncurry (γ_vec k) = fun p : ℝ≥0 × Ω ↦
            WithLp.toLp 2 (fun j : d ↦ (γ_vec k p.1 p.2).ofLp j) := by
          ext ⟨s, ω⟩ j; rfl
        rw [heq]
        exact (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).stronglyMeasurable.comp_measurable
          (measurable_pi_iff.mpr fun j ↦
            ((hγ_bi k j).isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable)
      have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod mΩ]
          (Function.uncurry D_drift) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod mΩ
        exact (stronglyMeasurable_const.mul (hU_prod_sm.inner (𝕜 := ℝ) hβ_sm)).add
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hγ_sm k).norm.pow 2)
      let B_ω (ω : Ω) : ℝ :=
        ‖ξ ω‖ ^ 2 + R ^ 2 + M_R ^ 2 + (Fintype.card κ : ℝ) * M_R ^ 2
      have hB_int : Integrable B_ω P :=
        (hξ_sq_int.add (integrable_const (R ^ 2 + M_R ^ 2 + (Fintype.card κ : ℝ) * M_R ^ 2))).congr
          (.of_forall fun ω ↦ by simp only [Pi.add_apply, B_ω]; ring)
      refine (hB_int.comp_snd (nnvolume.restrict (Set.Ioc 0 u₀))).mono hsm.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hU_norm_ae] with ⟨s, ω⟩ hω
      have hβ_le : ‖β_vec s ω‖ ≤ M_R := by
        dsimp only [β_vec]
        by_cases hg : gate s ω
        · rw [ite_eq_left hg]; have hm := hgate_mem s ω hg; exact hb_bd _ _ hm.1 hm.2
        · rw [ite_eq_right hg, norm_zero]; exact hMR_nn
      have hγ_le (k : κ) : ‖γ_vec k s ω‖ ≤ M_R := by
        dsimp only [γ_vec]
        by_cases hg : gate s ω
        · rw [ite_eq_left hg]; have hm := hgate_mem s ω hg; exact hσ_bd k _ _ hm.1 hm.2
        · rw [ite_eq_right hg, norm_zero]; exact hMR_nn
      have hmax_sq : (max ‖ξ ω‖ R) ^ 2 ≤ ‖ξ ω‖ ^ 2 + R ^ 2 := by
        rcases le_total ‖ξ ω‖ R with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg ‖ξ ω‖]
        · rw [max_eq_left h]; linarith [sq_nonneg R]
      have htri : |2 * ⟪U s ω, β_vec s ω⟫_ℝ + ∑ k : κ, ‖γ_vec k s ω‖ ^ 2| ≤ B_ω ω := by
        have hcs : |2 * ⟪U s ω, β_vec s ω⟫_ℝ| ≤ 2 * (max ‖ξ ω‖ R * M_R) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hω s) hβ_le (norm_nonneg _) (le_max_of_le_right hR.le))) (by norm_num)
        have hsq_m : 2 * (max ‖ξ ω‖ R * M_R) ≤ (max ‖ξ ω‖ R) ^ 2 + M_R ^ 2 := by
          nlinarith [sq_nonneg (max ‖ξ ω‖ R - M_R)]
        have hsum_γ : ∑ k : κ, ‖γ_vec k s ω‖ ^ 2 ≤ (Fintype.card κ : ℝ) * M_R ^ 2 := by
          calc ∑ k : κ, ‖γ_vec k s ω‖ ^ 2
              ≤ ∑ _k : κ, M_R ^ 2 := Finset.sum_le_sum fun k _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (hγ_le k) 2
            _ = (Fintype.card κ : ℝ) * M_R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        calc |2 * ⟪U s ω, β_vec s ω⟫_ℝ + ∑ k : κ, ‖γ_vec k s ω‖ ^ 2|
            ≤ |2 * ⟪U s ω, β_vec s ω⟫_ℝ| + |∑ k : κ, ‖γ_vec k s ω‖ ^ 2| := abs_add_le _ _
          _ = |2 * ⟪U s ω, β_vec s ω⟫_ℝ| + ∑ k : κ, ‖γ_vec k s ω‖ ^ 2 := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖γ_vec k s ω‖)]
          _ ≤ B_ω ω := by dsimp only [B_ω]; linarith
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by dsimp only [B_ω]; positivity)]
      exact htri
    have hG_prod_int : Integrable (Function.uncurry G_kh) μ_u := by
      have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod mΩ]
          (Function.uncurry G_kh) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod mΩ
        exact stronglyMeasurable_const.mul ((stronglyMeasurable_const.add
          (hU_prod_sm.norm.pow 2)).add (hD_prod_sm.norm.pow 2))
      let B_ω (ω : Ω) : ℝ := K * (1 + 2 * (‖ξ ω‖ ^ 2 + R ^ 2))
      have hB_int : Integrable B_ω P :=
        (((integrable_const (1 + 2 * R ^ 2)).add (hξ_sq_int.const_mul 2)).const_mul K).congr
          (.of_forall fun ω ↦ by simp only [Pi.add_apply, B_ω]; ring)
      refine (hB_int.comp_snd (nnvolume.restrict (Set.Ioc 0 u₀))).mono hsm.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hU_norm_ae] with ⟨s, ω⟩ hω
      have hdel_le : ‖delayPredictableSample τf ξ U s ω‖ ≤ max ‖ξ ω‖ R := by
        rw [delayPredictableSample_eq_of_continuous (hU_cont ω) s]
        exact norm_extendedDelayPath_le (le_max_left _ _) (fun v _ ↦ hω v)
          (sub_le_self _ (hτf_nonneg s))
      have hmax_sq : (max ‖ξ ω‖ R) ^ 2 ≤ ‖ξ ω‖ ^ 2 + R ^ 2 := by
        rcases le_total ‖ξ ω‖ R with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg ‖ξ ω‖]
        · rw [max_eq_left h]; linarith [sq_nonneg R]
      have hnn : 0 ≤ G_kh s ω := mul_nonneg hkh.1 (by positivity)
      have hBnn : 0 ≤ B_ω ω := mul_nonneg hkh.1 (by positivity)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hBnn]
      dsimp only [G_kh, B_ω]
      refine mul_le_mul_of_nonneg_left ?_ hkh.1
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hω s) 2,
        pow_le_pow_left₀ (norm_nonneg _) hdel_le 2]
    have hito_ae : (fun ω ↦ ‖U u₀ ω‖ ^ 2 - ‖U 0 ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ multiLocalItoIntegral hB' H_ito u₀ ω +
          ∫ s in Set.Ioc 0 u₀, D_drift s ω ∂nnvolume := by
      filter_upwards [hito] with ω hω
      have h1 := hω u₀ hu₀T
      have hiic : ∫ s in Set.Iic u₀, (fderiv ℝ (fun y : EuclideanSpace ℝ d ↦ ‖y‖ ^ 2) (U s ω)
          (β_vec s ω) + (1 / 2) * ∑ k : κ,
            fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ d ↦ ‖y‖ ^ 2)) (U s ω)
              (γ_vec k s ω) (γ_vec k s ω)) ∂nnvolume =
          ∫ s in Set.Ioc 0 u₀, D_drift s ω ∂nnvolume := by
        have hsub : nnvolume.restrict (Set.Iic u₀) = nnvolume.restrict (Set.Ioc 0 u₀) := by
          rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
        rw [hsub]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [D_drift]
        rw [fderiv_norm_sq]
        simp_rw [fderiv_fderiv_norm_sq]
        rw [← Finset.mul_sum]
        ring
      exact h1.trans (congrArg (_ + ·) hiic)
    have hM_int : Integrable (fun ω ↦ multiLocalItoIntegral hB' H_ito u₀ ω) P := by
      have hloc_ind : multiLocalItoIntegral hB' H_ito u₀ =ᵐ[P] indepMultiIto hB' H_ito u₀ := by
        filter_upwards [ae_all_iff.mpr fun k ↦
          ((hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_indist
            (hcB k) (hH_bi k)).ae_eq_eval u₀] with ω hω
        simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
        exact Finset.sum_congr rfl fun k _ ↦ hω k
      exact (hB'.memLp_indepMultiIto hcB hH_bi u₀).integrable one_le_two |>.congr hloc_ind.symm
    have hstep1 : ∫ ω, ‖U u₀ ω‖ ^ 2 ∂P - ∫ ω, ‖U 0 ω‖ ^ 2 ∂P =
        ∫ ω, ∫ s in Set.Ioc 0 u₀, D_drift s ω ∂nnvolume ∂P := by
      have hD_int_right : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 u₀, D_drift s ω ∂nnvolume) P :=
        hD_prod_int.integral_prod_right
      rw [← integral_sub (hU_int u₀) (hU_int 0), integral_congr_ae hito_ae,
        integral_add hM_int hD_int_right, hM_zero u₀, zero_add]
    have hstep2 : ∫ ω, ∫ s in Set.Ioc 0 u₀, D_drift s ω ∂nnvolume ∂P ≤
        ∫ s in Set.Ioc 0 u₀, ∫ ω, G_kh s ω ∂P ∂nnvolume := by
      have hm_le : ∫ p, Function.uncurry D_drift p ∂μ_u ≤
          ∫ p, Function.uncurry G_kh p ∂μ_u :=
        integral_mono hD_prod_int hG_prod_int fun p ↦ hD_le p.1 p.2
      rw [integral_prod_symm _ hD_prod_int, integral_prod _ hG_prod_int] at hm_le
      exact hm_le
    have hdelay_int (s : ℝ≥0) :
        Integrable (fun ω ↦ ‖delayPredictableSample τf ξ U s ω‖ ^ 2) P ∧
          ∫ ω, ‖delayPredictableSample τf ξ U s ω‖ ^ 2 ∂P ≤
            ∫ ω, ‖ξ ω‖ ^ 2 ∂P + ψ (s : ℝ) := by
      by_cases hs0 : (s : ℝ) - τf s ≤ 0
      · have heq : ∀ ω, delayPredictableSample τf ξ U s ω =
            ξ ω (clampDelayTime τ ((s : ℝ) - τf s)) := fun ω ↦ by
          simp only [delayPredictableSample_apply, hs0, ↓reduceIte]
        have hsm : StronglyMeasurable (fun ω ↦ ξ ω (clampDelayTime τ ((s : ℝ) - τf s))) :=
          ((ContinuousMap.measurable_eval (clampDelayTime τ ((s : ℝ) - τf s))).comp
            (hξ_meas'.mono (𝒢.le 0)).measurable).stronglyMeasurable
        have hint : Integrable (fun ω ↦ ‖delayPredictableSample τf ξ U s ω‖ ^ 2) P := by
          simp_rw [heq]
          refine hξ_sq_int.mono (hsm.norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((ξ ω).norm_coe_le_norm _) 2
        refine ⟨hint, ?_⟩
        calc ∫ ω, ‖delayPredictableSample τf ξ U s ω‖ ^ 2 ∂P
            ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_mono_ae hint hξ_sq_int (.of_forall fun ω ↦ by
                dsimp only; rw [heq ω]
                exact pow_le_pow_left₀ (norm_nonneg _) ((ξ ω).norm_coe_le_norm _) 2)
          _ ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P + ψ (s : ℝ) := le_add_of_nonneg_right (hψ_nn s.coe_nonneg)
      · have heq : ∀ ω, delayPredictableSample τf ξ U s ω =
            U (((s : ℝ) - τf s).toNNReal) ω := fun ω ↦ by
          rw [delayPredictableSample_eq_of_continuous (hU_cont ω) s,
            extendedDelayPath_of_pos _ _ (lt_of_not_ge hs0)]
        let r_s : ℝ≥0 := ((s : ℝ) - τf s).toNNReal
        have hr_le : r_s ≤ s := Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s])
        have hr_mem : (r_s : ℝ) ∈ Set.Icc (0 : ℝ) (s : ℝ) :=
          ⟨r_s.coe_nonneg, NNReal.coe_le_coe.mpr hr_le⟩
        have hint : Integrable (fun ω ↦ ‖delayPredictableSample τf ξ U s ω‖ ^ 2) P := by
          simp_rw [heq]; exact hU_int r_s
        refine ⟨hint, ?_⟩
        have heval : ∫ ω, ‖delayPredictableSample τf ξ U s ω‖ ^ 2 ∂P = φ (r_s : ℝ) := by
          simp_rw [heq]; simp only [φ, Real.toNNReal_coe]; rfl
        rw [heval]
        calc φ (r_s : ℝ) ≤ ψ (s : ℝ) := le_csSup (hψ_bdd (s : ℝ)) ⟨r_s, hr_mem, rfl⟩
          _ ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P + ψ (s : ℝ) :=
              le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
    have hslice_le (s : ℝ≥0) :
        ∫ ω, G_kh s ω ∂P ≤ K * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P) + 2 * K * ψ (s : ℝ) := by
      have h1 : ∫ ω, G_kh s ω ∂P =
          K * (1 + φ (s : ℝ) + ∫ ω, ‖delayPredictableSample τf ξ U s ω‖ ^ 2 ∂P) := by
        dsimp only [G_kh]
        have h1a : Integrable (fun ω ↦ 1 + ‖U s ω‖ ^ 2) P :=
          (integrable_const (1 : ℝ)).add (hU_int s)
        rw [integral_const_mul, integral_add h1a (hdelay_int s).1,
          integral_add (integrable_const (1 : ℝ)) (hU_int s), integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul, φ, Real.toNNReal_coe]
      have hφ_le : φ (s : ℝ) ≤ ψ (s : ℝ) :=
        le_csSup (hψ_bdd (s : ℝ)) ⟨s, ⟨s.coe_nonneg, le_rfl⟩, rfl⟩
      rw [h1]
      nlinarith [hkh.1, hφ_le, (hdelay_int s).2]
    let F_rhs (r : ℝ) : ℝ := K * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P) + 2 * K * ψ r
    have hF_cont : ContinuousOn F_rhs (Set.Icc 0 (T : ℝ)) :=
      continuousOn_const.add (continuousOn_const.mul hψ_cont)
    have hF_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ F_rhs r := by
      have hξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hψr := hψ_nn hr
      dsimp only [F_rhs]
      nlinarith [hkh.1]
    have hF_int_u : IntegrableOn (fun s : ℝ≥0 ↦ F_rhs (s : ℝ)) (Set.Ioc 0 u₀) nnvolume := by
      have hc : ContinuousOn (fun s : ℝ≥0 ↦ F_rhs (s : ℝ)) (Set.Icc 0 T) :=
        hF_cont.comp NNReal.continuous_coe.continuousOn
          fun _ hs ↦ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs.2⟩
      exact hc.integrableOn_Icc.mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hu₀T))
    have hstep3 : ∫ s in Set.Ioc 0 u₀, ∫ ω, G_kh s ω ∂P ∂nnvolume ≤
        ∫ s in Set.Ioc 0 u₀, F_rhs (s : ℝ) ∂nnvolume :=
      integral_mono_of_nonneg
        (.of_forall fun s ↦ integral_nonneg fun ω ↦ mul_nonneg hkh.1 (by positivity))
        hF_int_u (.of_forall fun s ↦ hslice_le s)
    have hcoe_map : ∫ s in Set.Ioc 0 u₀, F_rhs (s : ℝ) ∂nnvolume =
        ∫ s in Set.Ioc (0 : ℝ) u, F_rhs s ∂volume := by
      have h1 : ∫ s in Set.Ioc (0 : ℝ) u, F_rhs s =
          ∫ s in Set.Ioc (0 : ℝ) u, F_rhs s ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
        rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) u) ↦ hr.1.le]
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) u = Set.Ioc 0 u₀ := by
        ext s
        simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos]
        exact and_congr_right fun _ ↦ by
          dsimp only [u₀]
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1]
      rw [h1, (NNReal.isClosedEmbedding_coe.measurableEmbedding).setIntegral_map, hpre]
    have hstep4 : ∫ s in Set.Ioc (0 : ℝ) u, F_rhs s ∂volume ≤
        ∫ s in Set.Ioc (0 : ℝ) t, F_rhs s ∂volume := by
      refine setIntegral_mono_set (hF_cont.integrableOn_Icc.mono_set
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hF_nn hs.1.le)
        (.of_forall (Set.Ioc_subset_Ioc_right hu.2))
    have hstep5 : ∫ s in Set.Ioc (0 : ℝ) t, F_rhs s ∂volume =
        K * t * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P) + (2 * K) * ∫ s in (0 : ℝ)..t, ψ s := by
      rw [← intervalIntegral.integral_of_le ht.1]
      have hψ_ii : IntervalIntegrable ψ volume 0 t :=
        (hψ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hc_ii : IntervalIntegrable (fun _ : ℝ ↦ K * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P)) volume 0 t :=
        intervalIntegrable_const
      change ∫ s in (0 : ℝ)..t, (K * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P) + 2 * K * ψ s) = _
      rw [intervalIntegral.integral_add hc_ii (hψ_ii.const_mul (2 * K)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        smul_eq_mul, sub_zero]
      ring
    have hKt_le : K * t * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P) ≤ K * (T : ℝ) * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P) := by
      have hξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hkh.1) (by linarith)
    change φ u ≤ _
    dsimp only [φ]
    linarith [hU0_sq, hstep1, hstep2, hstep3, hcoe_map, hstep4, hstep5, hKt_le]
  have hT_mem : (T : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨T.coe_nonneg, le_rfl⟩
  have hgr_T := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont.integrableOn_Icc
    (by linarith [hkh.1]) ((ae_restrict_mem measurableSet_Icc).mono hgronwall) hT_mem
    (hgronwall (T : ℝ) hT_mem)
  have hφ_le_ψ : φ (T : ℝ) ≤ ψ (T : ℝ) :=
    le_csSup (hψ_bdd (T : ℝ)) ⟨(T : ℝ), hT_mem, rfl⟩
  have hres := hφ_le_ψ.trans hgr_T
  simpa only [φ, Real.toNNReal_coe, sub_zero] using hres


end ProbabilityTheory

end
end
