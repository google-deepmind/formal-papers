module

public import PaperLib.Probability.Diffusion.TwoBarrierExistence
public import PaperLib.Probability.Diffusion.TwoBarrierSDE
public import PaperLib.Probability.StochasticCalculus.CagladVariation
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.CagladTwoRegulator
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.TimeMeasure

/-!
# Càglàd Initial-Jump Control and Unconstrained `C¹` Uniqueness for Two-Barrier Reflected SDEs

Representation of continuous two-barrier reflected Brownian SDE solutions on $[\alpha, \beta]$
($\alpha < \beta$) via an initial-jump càglàd finite-variation control
$\xi(0) = 0$, $\xi(t) = \ell^+_t - \ell^-_t$ ($t > 0$) under filtration null-completeness,
continuous-variation boundary-support Stieltjes identities, and unconstrained `C¹` pathwise
uniqueness via exit-time localization, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.cagladTwoBarrierControl`, `ProbabilityTheory.cagladTwoBarrierDriver`,
  `ProbabilityTheory.cagladTwoBarrierState`: null-set-regularized càglàd control, continuous
  Itô driver, and constrained state process.
* `ProbabilityTheory.isCagladBVZero_cagladTwoBarrierControl`,
  `ProbabilityTheory.cagladTwoBarrierControl_stronglyAdapted`,
  `ProbabilityTheory.cagladJumpPos_cagladTwoBarrierControl_zero`,
  `ProbabilityTheory.cagladJumpNeg_cagladTwoBarrierControl_zero`,
  `ProbabilityTheory.cagladJump_cagladTwoBarrierControl_of_pos`: finite-variation, adaptedness,
  and initial-jump structure.
* `ProbabilityTheory.ae_setIntegral_cagladContPos_cagladTwoBarrierControl`,
  `ProbabilityTheory.ae_setIntegral_cagladContNeg_cagladTwoBarrierControl`: continuous-variation
  boundary-support Stieltjes integral identities on $[\alpha, \beta]$.
* `ProbabilityTheory.isItoProcess_cagladTwoBarrierDriver`,
  `ProbabilityTheory.indist_of_unconstrained_cagladReflectedSDE`: unconstrained `C¹` Itô
  representation and pathwise uniqueness.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section CagladControlAndC1Uniqueness

private lemma continuousOn_of_lipschitzOn_Icc {α β K : ℝ} (hK : 0 ≤ K) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |f x - f y| ≤ K * |x - y|) :
    ContinuousOn f (Icc α β) :=
  (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun x hx y hy ↦ by
    simpa [Real.coe_toNNReal K hK, Real.dist_eq] using hf x hx y hy).continuousOn

private lemma exists_bound_clamp_of_lipschitz {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |f x - f y| ≤ K * |x - y|) :
    Continuous (fun y ↦ f (Set.projIcc α β hαβ.le y : ℝ)) ∧
      (∀ y₁ y₂ : ℝ, |f (Set.projIcc α β hαβ.le y₁ : ℝ) -
        f (Set.projIcc α β hαβ.le y₂ : ℝ)| ≤ K * |y₁ - y₂|) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |f (Set.projIcc α β hαβ.le y : ℝ)| ≤ M := by
  have hf_cont := continuousOn_of_lipschitzOn_Icc hK hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine ⟨hf_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun y ↦ (Set.projIcc α β hαβ.le y).property,
    fun y₁ y₂ ↦ (hf _ (Set.projIcc α β hαβ.le y₁).property _
        (Set.projIcc α β hαβ.le y₂).property).trans
      (mul_le_mul_of_nonneg_left (by simpa [Subtype.dist_eq, Real.dist_eq] using
        (LipschitzWith.projIcc hαβ.le).dist_le_mul y₁ y₂) hK),
    max M 0, le_max_right _ _, fun y ↦ (show |f (Set.projIcc α β hαβ.le y : ℝ)| ≤ M by
      simpa [Real.norm_eq_abs] using hM _ (Set.projIcc α β hαβ.le y).property).trans
          (le_max_left _ _)⟩

private lemma lipschitz_on_Icc_of_contDiffOn {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ K * |u - v|) ∧
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ K * |u - v|) := by
  obtain ⟨Kf, hKf⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  obtain ⟨Kg, hKg⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  refine ⟨(max Kf Kg : ℝ≥0), NNReal.coe_nonneg _, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · simpa [Real.dist_eq] using (hKf.dist_le_mul u hu v hv).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left Kf Kg)) (abs_nonneg _))
  · simpa [Real.dist_eq] using (hKg.dist_le_mul u hu v hv).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right Kf Kg)) (abs_nonneg _))

private lemma isStronglyPredictable_comp_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    {f : ℝ → ℝ} (hf : Continuous f) : IsStronglyPredictable ℱ (fun t ω ↦ f (X t ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hf.comp_stronglyMeasurable hX

private lemma integrableOn_of_stronglyPredictable_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    {M : ℝ} (hM : ∀ s ω, |H s ω| ≤ M) (ω : Ω) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ H s ω) (Ioc 0 T) nnvolume :=
  Integrable.mono'
    (integrableOn_const (C := M) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
    (((hH.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hM s ω)

private lemma stieltjes_measure_eq_of_sub_zero_eq {f g : StieltjesFunction ℝ≥0}
    (hfg : ∀ t : ℝ≥0, f t - f 0 = g t - g 0) : f.measure = g.measure := by
  have hIic (h : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
      h.measure (Iic t) = ENNReal.ofReal (h t - h 0) := by
    have hbot : IsBot (0 : ℝ≥0) := isBot_bot
    rw [show Iic t = Icc (0 : ℝ≥0) t by ext s; simp,
      StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot]
  exact Measure.ext_of_generateFrom_of_iUnion (range (Iic : ℝ≥0 → Set ℝ≥0))
    (fun n : ℕ ↦ Iic (n : ℝ≥0))
    (by rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic])
    (by rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _; exact ⟨min r₁ r₂, by ext s; simp⟩)
    (by ext s; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge s)
    (fun n ↦ ⟨(n : ℝ≥0), rfl⟩) (fun n ↦ by rw [hIic]; exact ENNReal.ofReal_lt_top.ne)
    (by rintro _ ⟨r, rfl⟩; rw [hIic, hIic, hfg r])

private lemma continuous_ite_mem_const {Ω : Type*} (N : Set Ω) [DecidablePred (· ∈ N)]
    (c : ℝ) (f : ℝ≥0 → Ω → ℝ) (hf : ∀ ω ∉ N, Continuous fun t ↦ f t ω) (ω : Ω) :
    Continuous fun t ↦ if ω ∈ N then c else f t ω := by
  by_cases hω : ω ∈ N
  · exact (continuous_const : Continuous fun _ : ℝ≥0 ↦ c).congr fun _ ↦ by simp [hω]
  · exact (hf ω hω).congr fun _ ↦ by simp [hω]

private abbrev TwoBarrierGoodPath {Ω : Type*} (α β : ℝ) (x : ℝ)
    (X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  Continuous (fun t ↦ Y t ω) ∧ Continuous (fun t ↦ X t ω) ∧
    Continuous (fun t ↦ ℓPos t ω) ∧ Continuous (fun t ↦ ℓNeg t ω) ∧
    Y 0 ω = x ∧ (∀ t, X t ω = Y t ω + ℓPos t ω - ℓNeg t ω) ∧
    (∀ t, X t ω ∈ Icc α β) ∧ ℓPos 0 ω = max 0 (α - x) ∧ ℓNeg 0 ω = max 0 (x - β) ∧
    Monotone (fun t ↦ ℓPos t ω) ∧ Monotone (fun t ↦ ℓNeg t ω) ∧
    (∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Icc s t, α < X u ω) → ℓPos t ω = ℓPos s ω) ∧
    (∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Icc s t, X u ω < β) → ℓNeg t ω = ℓNeg s ω)

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} {α β : ℝ} {b σ : ℝ → ℝ} {x : ℝ} {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ}

private lemma exists_twoBarrier_badNullSet
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧
      ∀ ω, ω ∉ N → TwoBarrierGoodPath α β x X Y ℓPos ℓNeg ω := by
  have hIcc {s t : ℝ≥0} {u : ℝ} (hu : u ∈ Icc (s : ℝ) (t : ℝ)) : u.toNNReal ∈ Icc s t :=
    ⟨NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal u (s.coe_nonneg.trans hu.1)] using hu.1),
      Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
  have hgood : ∀ᵐ ω ∂P, TwoBarrierGoodPath α β x X Y ℓPos ℓNeg ω := by
    filter_upwards [hsol.ae_continuous_Y, hsol.ae_continuous_X, hsol.ae_continuous_ℓPos,
      hsol.ae_continuous_ℓNeg, hsol.y_zero_ae_eq, hsol.ae_eq_add_sub, hsol.ae_mem_Icc,
      hsol.ae_ℓPos_zero_eq, hsol.ae_ℓNeg_zero_eq, hsol.ae_monotone_ℓPos, hsol.ae_monotone_ℓNeg,
      hsol.ae_isTwoBarrierSkorokhodOn] with ω cY cX cP cN y0 add mem P0 N0 Pm Nm sk
    refine ⟨cY, cX, cP, cN, y0, add, mem, P0, N0, Pm, Nm, ?_, ?_⟩
    · intro s t hst hgt
      simpa only [Real.toNNReal_coe] using (sk t).2.2.2.2.2.2.1
        ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hst⟩ ⟨t.coe_nonneg, le_rfl⟩
        (NNReal.coe_le_coe.mpr hst) fun u hu ↦ by simpa using hgt u.toNNReal (hIcc hu)
    · intro s t hst hlt
      simpa only [Real.toNNReal_coe] using (sk t).2.2.2.2.2.2.2
        ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hst⟩ ⟨t.coe_nonneg, le_rfl⟩
        (NNReal.coe_le_coe.mpr hst) fun u hu ↦ by simpa using hlt u.toNNReal (hIcc hu)
  obtain ⟨N, hsub, hNm, hNP⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  exact ⟨N, hNm, hNP, fun ω hω ↦ not_not.mp fun hc ↦ hω (hsub hc)⟩

private def twoBarrierBadSet
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) : Set Ω :=
  (exists_twoBarrier_badNullSet hsol).choose

private lemma twoBarrierBadSet_measurable
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    MeasurableSet (twoBarrierBadSet hsol) := (exists_twoBarrier_badNullSet hsol).choose_spec.1

private lemma twoBarrierBadSet_null
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    P (twoBarrierBadSet hsol) = 0 := (exists_twoBarrier_badNullSet hsol).choose_spec.2.1

private lemma twoBarrierBadSet_ae_not_mem
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ω ∉ twoBarrierBadSet hsol :=
  compl_mem_ae_iff.mpr (by simpa using twoBarrierBadSet_null hsol)

private lemma twoBarrierBadSet_good
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    {ω : Ω} (hω : ω ∉ twoBarrierBadSet hsol) : TwoBarrierGoodPath α β x X Y ℓPos ℓNeg ω :=
  (exists_twoBarrier_badNullSet hsol).choose_spec.2.2 ω hω

/-- Canonical càglàd initial-jump control `ξ(0, ω) = 0`, `ξ(t, ω) = ℓPos t ω - ℓNeg t ω`
(`t > 0`) outside a fixed measurable `P`-null set, zeroed out on the null set. -/
def cagladTwoBarrierControl
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ twoBarrierBadSet hsol then 0 else if t = 0 then 0 else ℓPos t ω - ℓNeg t ω

/-- Vanishing at `t = 0` of `ProbabilityTheory.cagladTwoBarrierControl` for all `ω`. -/
@[simp, grind =]
theorem cagladTwoBarrierControl_zero
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) (ω : Ω) :
    cagladTwoBarrierControl hsol 0 ω = 0 := by classical simp [cagladTwoBarrierControl]

/-- Almost-sure indistinguishability of `ProbabilityTheory.cagladTwoBarrierControl` with
`fun t ω ↦ if t = 0 then 0 else ℓPos t ω - ℓNeg t ω`. -/
theorem cagladTwoBarrierControl_ae_eq
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    cagladTwoBarrierControl hsol ≡ᵐ[P] fun t ω ↦ if t = 0 then 0 else ℓPos t ω - ℓNeg t ω := by
  classical
  exact (twoBarrierBadSet_ae_not_mem hsol).mono fun ω hω t ↦ by simp [cagladTwoBarrierControl, hω]

/-- Regularized continuous Itô driver agreeing `P`-indistinguishably with `Y` and equal to `x`
everywhere at `t = 0`. -/
def cagladTwoBarrierDriver
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ twoBarrierBadSet hsol then x else Y t ω

/-- Everywhere initial equality `cagladTwoBarrierDriver hsol 0 ω = x`. -/
@[simp, grind =]
theorem cagladTwoBarrierDriver_zero
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) (ω : Ω) :
    cagladTwoBarrierDriver hsol 0 ω = x := by
  classical
  dsimp only [cagladTwoBarrierDriver]; split_ifs with hω
  exacts [rfl, (twoBarrierBadSet_good hsol hω).2.2.2.2.1]

/-- Almost-sure indistinguishability `cagladTwoBarrierDriver hsol ≡ᵐ[P] Y`. -/
theorem cagladTwoBarrierDriver_ae_eq
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    cagladTwoBarrierDriver hsol ≡ᵐ[P] Y := by
  classical
  exact (twoBarrierBadSet_ae_not_mem hsol).mono fun ω hω t ↦ by simp [cagladTwoBarrierDriver, hω]

/-- Unconstrained càglàd-controlled state `cagladTwoBarrierDriver + cagladTwoBarrierControl`. -/
def cagladTwoBarrierState
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  cagladTwoBarrierDriver hsol t ω + cagladTwoBarrierControl hsol t ω

/-- Definitional unfolding of `ProbabilityTheory.cagladTwoBarrierState`. -/
theorem cagladTwoBarrierState_def
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    cagladTwoBarrierState hsol =
      fun t ω ↦ cagladTwoBarrierDriver hsol t ω + cagladTwoBarrierControl hsol t ω := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.cagladTwoBarrierState`. -/
@[simp, grind =]
theorem cagladTwoBarrierState_apply
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (t : ℝ≥0) (ω : Ω) :
    cagladTwoBarrierState hsol t ω =
      cagladTwoBarrierDriver hsol t ω + cagladTwoBarrierControl hsol t ω := by rfl

private lemma cagladTwoBarrierControl_shifted_props
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    {ω : Ω} (hω : ω ∉ twoBarrierBadSet hsol) :
    let dPos := max 0 (α - x); let dNeg := max 0 (x - β)
    let ℓP₀ : ℝ≥0 → ℝ := fun t ↦ ℓPos t ω - dPos; let ℓN₀ : ℝ≥0 → ℝ := fun t ↦ ℓNeg t ω - dNeg
    0 ≤ dPos ∧ 0 ≤ dNeg ∧ (dPos = 0 ∨ dNeg = 0) ∧ ℓP₀ 0 = 0 ∧ ℓN₀ 0 = 0 ∧
      Continuous ℓP₀ ∧ Continuous ℓN₀ ∧ Monotone ℓP₀ ∧ Monotone ℓN₀ ∧
      Continuous (fun t ↦ X t ω) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Icc s t, α < X u ω) → ℓP₀ t = ℓP₀ s) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Icc s t, X u ω < β) → ℓN₀ t = ℓN₀ s) ∧
      (∀ t : ℝ≥0, cagladTwoBarrierControl hsol t ω =
        if t = 0 then 0 else (dPos - dNeg) + (ℓP₀ t - ℓN₀ t)) := by
  classical
  rcases twoBarrierBadSet_good hsol hω with
    ⟨_, hcX, hcP, hcN, _, _, _, hP0, hN0, hPm, hNm, hfp, hfn⟩
  refine ⟨le_max_left _ _, le_max_left _ _,
    (le_or_gt α x).elim (fun h ↦ Or.inl (max_eq_left (sub_nonpos.mpr h)))
      (fun h ↦ Or.inr (max_eq_left (sub_nonpos.mpr (h.le.trans hsol.lt.le)))),
    sub_eq_zero.mpr hP0, sub_eq_zero.mpr hN0, hcP.sub continuous_const, hcN.sub continuous_const,
    fun _ _ h ↦ sub_le_sub_right (hPm h) _, fun _ _ h ↦ sub_le_sub_right (hNm h) _, hcX,
    fun s t hst hgt ↦ by dsimp only; rw [hfp hst hgt],
    fun s t hst hlt ↦ by dsimp only; rw [hfn hst hlt], fun t ↦ ?_⟩
  dsimp only [cagladTwoBarrierControl]; simp only [hω, ↓reduceIte]; split_ifs <;> ring

/-- Every trajectory of `ProbabilityTheory.cagladTwoBarrierControl` satisfies
`ProbabilityTheory.IsCagladBVZero`. -/
theorem isCagladBVZero_cagladTwoBarrierControl
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) (ω : Ω) :
    IsCagladBVZero (fun t ↦ cagladTwoBarrierControl hsol t ω) := by
  classical
  by_cases hω : ω ∈ twoBarrierBadSet hsol
  · rw [show (fun t ↦ cagladTwoBarrierControl hsol t ω) = 0 from
      funext fun t ↦ by simp [cagladTwoBarrierControl, hω]]; exact IsCagladBVZero.zero
  · rcases cagladTwoBarrierControl_shifted_props hsol hω with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact isCagladBVZero_of_twoRegulator_initialJump h1 h2 h3 hsol.lt h4 h5 h6 h7 h8 h9 h10
      h11 h12 h13

/-- Under null-completeness of `ℱ 0`, `ProbabilityTheory.cagladTwoBarrierControl` is strongly
`ℱ`-adapted. -/
theorem cagladTwoBarrierControl_stronglyAdapted
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) :
    StronglyAdapted ℱ (cagladTwoBarrierControl hsol) := fun t ↦ by
  classical
  have hbad := ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hnull _ (twoBarrierBadSet_measurable hsol)
    (twoBarrierBadSet_null hsol))
  by_cases ht : t = 0
  · subst ht; rw [show cagladTwoBarrierControl hsol 0 = fun _ ↦ 0 from
      funext (cagladTwoBarrierControl_zero hsol)]; exact stronglyMeasurable_const
  · rw [show cagladTwoBarrierControl hsol t = fun ω ↦ if ω ∈ twoBarrierBadSet hsol then 0
      else ℓPos t ω - ℓNeg t ω from funext fun ω ↦ by simp [cagladTwoBarrierControl, ht]]
    exact StronglyMeasurable.ite hbad stronglyMeasurable_const
      ((hsol.stronglyAdapted_ℓPos t).sub (hsol.stronglyAdapted_ℓNeg t))

/-- Initial positive jump `max 0 (α - x)` of `ProbabilityTheory.cagladTwoBarrierControl` at `0`. -/
theorem cagladJumpPos_cagladTwoBarrierControl_zero
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, cagladJumpPos (fun t ↦ cagladTwoBarrierControl hsol t ω) 0 = max 0 (α - x) :=
  (twoBarrierBadSet_ae_not_mem hsol).mono fun _ hω ↦ by
    rcases cagladTwoBarrierControl_shifted_props hsol hω with
      ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, _, _, h13⟩
    exact cagladJumpPos_zero_of_twoRegulator_initialJump h1 h2 h3 h4 h5 h6 h7 h13

/-- Initial negative jump `max 0 (x - β)` of `ProbabilityTheory.cagladTwoBarrierControl` at `0`. -/
theorem cagladJumpNeg_cagladTwoBarrierControl_zero
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, cagladJumpNeg (fun t ↦ cagladTwoBarrierControl hsol t ω) 0 = max 0 (x - β) :=
  (twoBarrierBadSet_ae_not_mem hsol).mono fun _ hω ↦ by
    rcases cagladTwoBarrierControl_shifted_props hsol hω with
      ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, _, _, h13⟩
    exact cagladJumpNeg_zero_of_twoRegulator_initialJump h1 h2 h3 h4 h5 h6 h7 h13

/-- Vanishing of jumps of `ProbabilityTheory.cagladTwoBarrierControl` at all `t > 0`. -/
theorem cagladJump_cagladTwoBarrierControl_of_pos
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (ω : Ω) {t : ℝ≥0} (ht : 0 < t) :
    cagladJump (fun s ↦ cagladTwoBarrierControl hsol s ω) t = 0 := by
  classical
  by_cases hω : ω ∈ twoBarrierBadSet hsol
  · rw [show (fun s ↦ cagladTwoBarrierControl hsol s ω) = fun _ ↦ (0 : ℝ) from
        funext fun s ↦ by simp [cagladTwoBarrierControl, hω], cagladJump_apply,
      rightLim_eq_of_tendsto (f := fun _ : ℝ≥0 ↦ (0 : ℝ)) tendsto_const_nhds, sub_self]
  · rcases cagladTwoBarrierControl_shifted_props hsol hω with
      ⟨_, _, _, _, _, h6, h7, _, _, _, _, _, h13⟩
    exact cagladJump_of_pos_of_twoRegulator_initialJump h6 h7 h13 ht

/-- Continuous positive Stieltjes integral identity for
`ProbabilityTheory.cagladTwoBarrierControl` at the lower barrier `α`. -/
theorem ae_setIntegral_cagladContPos_cagladTwoBarrierControl
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P,
      let μ := (cagladContPosStieltjes (fun t ↦ cagladTwoBarrierControl hsol t ω)
        (isCagladBVZero_cagladTwoBarrierControl hsol ω)).measure
      (∀ᵐ s ∂μ, X s ω = α) ∧ ∀ (g : ℝ → ℝ) (T : ℝ≥0),
        ∫ s in Ioc 0 T, g (X s ω) ∂μ = g α * (ℓPos T ω - max 0 (α - x)) := by
  filter_upwards [twoBarrierBadSet_ae_not_mem hsol,
    ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_pos hsol] with ω hω hst
  rcases cagladTwoBarrierControl_shifted_props hsol hω with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  let L : StieltjesFunction ℝ≥0 := ⟨fun t ↦ ℓPos t ω,
    (twoBarrierBadSet_good hsol hω).2.2.2.2.2.2.2.2.2.1,
    fun _ ↦ (twoBarrierBadSet_good hsol hω).2.2.1.continuousAt.continuousWithinAt⟩
  let L₀ : StieltjesFunction ℝ≥0 :=
    ⟨fun t ↦ ℓPos t ω - max 0 (α - x), h8, fun _ ↦ h6.continuousAt.continuousWithinAt⟩
  have hμ : (cagladContPosStieltjes (fun t ↦ cagladTwoBarrierControl hsol t ω)
      (isCagladBVZero_cagladTwoBarrierControl hsol ω)).measure = L.measure :=
    (measure_cagladContPosStieltjes_of_twoRegulator_initialJump
      (isCagladBVZero_cagladTwoBarrierControl hsol ω) L₀ (fun _ ↦ rfl)
      h1 h2 h3 hsol.lt h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).trans
      (stieltjes_measure_eq_of_sub_zero_eq fun t ↦
        show (ℓPos t ω - max 0 (α - x)) - (ℓPos 0 ω - max 0 (α - x)) = ℓPos t ω - ℓPos 0 ω by
          ring)
  simpa only [hμ] using hst L (fun _ ↦ rfl)

/-- Continuous negative Stieltjes integral identity for
`ProbabilityTheory.cagladTwoBarrierControl` at the upper barrier `β`. -/
theorem ae_setIntegral_cagladContNeg_cagladTwoBarrierControl
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P,
      let μ := (cagladContNegStieltjes (fun t ↦ cagladTwoBarrierControl hsol t ω)
        (isCagladBVZero_cagladTwoBarrierControl hsol ω)).measure
      (∀ᵐ s ∂μ, X s ω = β) ∧ ∀ (g : ℝ → ℝ) (T : ℝ≥0),
        ∫ s in Ioc 0 T, g (X s ω) ∂μ = g β * (ℓNeg T ω - max 0 (x - β)) := by
  filter_upwards [twoBarrierBadSet_ae_not_mem hsol,
    ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_neg hsol] with ω hω hst
  rcases cagladTwoBarrierControl_shifted_props hsol hω with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  let L : StieltjesFunction ℝ≥0 := ⟨fun t ↦ ℓNeg t ω,
    (twoBarrierBadSet_good hsol hω).2.2.2.2.2.2.2.2.2.2.1,
    fun _ ↦ (twoBarrierBadSet_good hsol hω).2.2.2.1.continuousAt.continuousWithinAt⟩
  let L₀ : StieltjesFunction ℝ≥0 :=
    ⟨fun t ↦ ℓNeg t ω - max 0 (x - β), h9, fun _ ↦ h7.continuousAt.continuousWithinAt⟩
  have hμ : (cagladContNegStieltjes (fun t ↦ cagladTwoBarrierControl hsol t ω)
      (isCagladBVZero_cagladTwoBarrierControl hsol ω)).measure = L.measure :=
    (measure_cagladContNegStieltjes_of_twoRegulator_initialJump
      (isCagladBVZero_cagladTwoBarrierControl hsol ω) L₀ (fun _ ↦ rfl)
      h1 h2 h3 hsol.lt h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).trans
      (stieltjes_measure_eq_of_sub_zero_eq fun t ↦
        show (ℓNeg t ω - max 0 (x - β)) - (ℓNeg 0 ω - max 0 (x - β)) = ℓNeg t ω - ℓNeg 0 ω by
          ring)
  simpa only [hμ] using hst L (fun _ ↦ rfl)

private lemma cagladTwoBarrierState_eq_of_pos
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    {ω : Ω} (hω : ω ∉ twoBarrierBadSet hsol) {t : ℝ≥0} (ht : 0 < t) :
    cagladTwoBarrierState hsol t ω = X t ω := by
  classical
  rw [cagladTwoBarrierState_apply, cagladTwoBarrierDriver, cagladTwoBarrierControl]
  simp only [hω, ht.ne', ↓reduceIte, (twoBarrierBadSet_good hsol hω).2.2.2.2.2.1 t]; ring

/-- Almost-sure initial equality `cagladTwoBarrierState hsol 0 =ᵐ[P] fun _ ↦ x`. -/
theorem cagladTwoBarrierState_zero_ae_eq
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    cagladTwoBarrierState hsol 0 =ᵐ[P] fun _ ↦ x := .of_forall fun ω ↦ by
  rw [cagladTwoBarrierState_apply, cagladTwoBarrierDriver_zero,
    cagladTwoBarrierControl_zero, add_zero]

/-- Almost-sure confinement of `ProbabilityTheory.cagladTwoBarrierState` in `[α, β]` for `t > 0`. -/
theorem cagladTwoBarrierState_ae_mem_Icc_of_pos
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → cagladTwoBarrierState hsol t ω ∈ Icc α β :=
  (twoBarrierBadSet_ae_not_mem hsol).mono fun _ hω _ ht ↦
    cagladTwoBarrierState_eq_of_pos hsol hω ht ▸ (twoBarrierBadSet_good hsol hω).2.2.2.2.2.2.1 _

/-- `ProbabilityTheory.cagladTwoBarrierDriver` is a continuous Itô process driven by `W` with
drift `b ∘ cagladTwoBarrierState` and diffusion `σ ∘ cagladTwoBarrierState` under
null-completeness of `ℱ 0`, without requiring continuity of `b` or `σ`. -/
theorem isItoProcess_cagladTwoBarrierDriver
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) :
    IsItoProcess ℱ W P (cagladTwoBarrierDriver hsol)
      (fun t ω ↦ b (cagladTwoBarrierState hsol t ω))
      (fun t ω ↦ σ (cagladTwoBarrierState hsol t ω)) := by
  classical
  have hW := hsol.isFilteredPreBrownian; have hcW := hsol.isItoProcess.ae_continuous_W
  have hbad0 : MeasurableSet[ℱ 0] (twoBarrierBadSet hsol) :=
    hnull _ (twoBarrierBadSet_measurable hsol) (twoBarrierBadSet_null hsol)
  have hYc_sa : StronglyAdapted ℱ (cagladTwoBarrierDriver hsol) := fun t ↦
    StronglyMeasurable.ite (ℱ.mono zero_le _ hbad0) stronglyMeasurable_const
      (hsol.isItoProcess.stronglyAdapted_X t)
  have hYc_cont : ∀ ω, Continuous fun t ↦ cagladTwoBarrierDriver hsol t ω :=
    continuous_ite_mem_const (twoBarrierBadSet hsol) x Y fun _ hω ↦
      (twoBarrierBadSet_good hsol hω).1
  let S : Set (ℝ≥0 × Ω) :=
    ({(0 : ℝ≥0)} ×ˢ (univ : Set Ω)) ∪ ⋃ n : ℕ, Ioc 0 (n : ℝ≥0) ×ˢ twoBarrierBadSet hsol
  have hS_meas : MeasurableSet[ℱ.predictable] S :=
    (ℱ.measurableSet_predictable_of_mem_elementarySets
      (ℱ.singleton_bot_prod_mem_elementarySets MeasurableSet.univ)).union
      (MeasurableSet.iUnion fun n ↦ ℱ.measurableSet_predictable_of_mem_elementarySets
        (ℱ.Ioc_prod_mem_elementarySets 0 n hbad0))
  have hsp_of (f : ℝ → ℝ) (hf : IsStronglyPredictable ℱ fun t ω ↦ f (X t ω)) :
      IsStronglyPredictable ℱ fun t ω ↦ f (cagladTwoBarrierState hsol t ω) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (fun t ω ↦ f (cagladTwoBarrierState hsol t ω)) =
        fun p : ℝ≥0 × Ω ↦ if p ∈ S then f x else f (X p.1 p.2) from funext fun ⟨t, ω⟩ ↦ by
      by_cases ht0 : t = 0
      · subst ht0; simp [show ((0 : ℝ≥0), ω) ∈ S from Or.inl ⟨rfl, trivial⟩]
      · by_cases hω : ω ∈ twoBarrierBadSet hsol
        · obtain ⟨n, hn⟩ := exists_nat_ge t
          simp [show (t, ω) ∈ S from Or.inr (mem_iUnion.mpr ⟨n, ⟨pos_iff_ne_zero.mpr ht0, hn⟩,
            hω⟩), cagladTwoBarrierState_apply, cagladTwoBarrierDriver, cagladTwoBarrierControl, hω]
        · have hnot : (t, ω) ∉ S := by
            simp only [S, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_iUnion]
            rintro (ht' | ⟨_, _, hω'⟩) <;> [exact ht0 ht'; exact hω hω']
          simp only [Function.uncurry_apply_pair, hnot, ↓reduceIte,
            cagladTwoBarrierState_eq_of_pos hsol hω (pos_iff_ne_zero.mpr ht0)]]
    exact StronglyMeasurable.ite hS_meas stronglyMeasurable_const hf
  have hXc_ae : ∀ᵐ ω ∂P, ∀ t, 0 < t → cagladTwoBarrierState hsol t ω = X t ω :=
    (twoBarrierBadSet_ae_not_mem hsol).mono fun ω hω _ ht ↦
      cagladTwoBarrierState_eq_of_pos hsol hω ht
  have hσ_loc : LocallyBrownianIntegrable ℱ P (fun t ω ↦ σ (cagladTwoBarrierState hsol t ω)) :=
    hsol.isItoProcess.locallyBrownianIntegrable_diff.congr
      (hsp_of σ hsol.isItoProcess.locallyBrownianIntegrable_diff.isStronglyPredictable) <|
      hXc_ae.mono fun ω hω T ↦ by
        rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by dsimp only; rw [hω s hs.1]
  have hIto_eq := hW.localItoIntegral_congr_indist hcW hσ_loc
    hsol.isItoProcess.locallyBrownianIntegrable_diff.isStronglyPredictable fun _ ↦
      hXc_ae.mono fun ω hω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by rw [hω s hs.1]
  refine ⟨hW, hcW, hYc_sa.isStronglyPredictable_of_continuous hYc_cont, .of_forall hYc_cont,
    hsp_of b hsol.isItoProcess.stronglyPredictable_drift, ?_, hσ_loc, ?_⟩
  · filter_upwards [hXc_ae, hsol.isItoProcess.ae_integrableOn_drift] with ω hω hi T
    exact (hi T).congr_fun (fun s hs ↦ by dsimp only; rw [hω s hs.1]) measurableSet_Ioc
  · filter_upwards [hsol.isItoProcess.eq_indist, hsol.y_zero_ae_eq,
      cagladTwoBarrierDriver_ae_eq hsol, hXc_ae, hIto_eq] with ω heq hy0 hYc hXω hloc t
    rw [hYc t, heq t, cagladTwoBarrierDriver_zero, hy0, hloc t,
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg b (hXω s hs.1).symm]

/-- **Unconstrained `C¹` pathwise uniqueness** with càglàd two-barrier control: when `b` and `σ`
are globally `C¹` (`ContDiff ℝ 1`) and `ℱ 0` contains all `P`-measurable `P`-null sets, any
solution `(X', Y')` to the unconstrained controlled SDE with `Y' 0 =ᵐ[P] fun _ ↦ x` and
`X' ≡ᵐ[P] Y' + cagladTwoBarrierControl hsol` is `P`-indistinguishable from
`(cagladTwoBarrierState hsol, cagladTwoBarrierDriver hsol)`. -/
theorem indist_of_unconstrained_cagladReflectedSDE
    (hsol : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    {X' Y' : ℝ≥0 → Ω → ℝ}
    (hY'_ito : IsItoProcess ℱ W P Y' (fun t ω ↦ b (X' t ω)) (fun t ω ↦ σ (X' t ω)))
    (hY'_0 : Y' 0 =ᵐ[P] fun _ ↦ x)
    (hX'_eq : X' ≡ᵐ[P] fun t ω ↦ Y' t ω + cagladTwoBarrierControl hsol t ω) :
    X' ≡ᵐ[P] cagladTwoBarrierState hsol ∧ Y' ≡ᵐ[P] cagladTwoBarrierDriver hsol := by
  classical
  have hW := hsol.isFilteredPreBrownian; have hcW := hsol.isItoProcess.ae_continuous_W
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; have hαβ : α < β := hsol.lt
  have hgood' : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y' t ω) ∧ Y' 0 ω = x ∧
      ∀ t, X' t ω = Y' t ω + cagladTwoBarrierControl hsol t ω :=
    (hY'_ito.ae_continuous_X.and (hY'_0.and hX'_eq)).mono fun _ h ↦ h
  obtain ⟨N', hN'_sub, hN'_m, hN'_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood')
  let bad := twoBarrierBadSet hsol
  have hbad_ℱ0 := hnull _ (twoBarrierBadSet_measurable hsol) (twoBarrierBadSet_null hsol)
  let N := N' ∪ bad
  have hN_ℱ0 := (hnull _ hN'_m hN'_0).union hbad_ℱ0
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N :=
    ((ae_iff.mpr (by simpa using hN'_0)).and (twoBarrierBadSet_ae_not_mem hsol)).mono
      fun _ ⟨h1, h2⟩ h ↦ h.elim h1 h2
  let x₀ : ℝ := min β (max α x)
  have hx₀_mem : x₀ ∈ Icc α β := ⟨le_min hαβ.le (le_max_left _ _), min_le_left _ _⟩
  have hx_proj : x + (max 0 (α - x) - max 0 (x - β)) = x₀ := by
    dsimp only [x₀]; simp only [max_def, min_def]; split_ifs <;> linarith
  let Z' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then x₀ else Y' t ω + (ℓPos t ω - ℓNeg t ω)
  let Zc : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ bad then x₀ else Y t ω + (ℓPos t ω - ℓNeg t ω)
  have hZ'_cont : ∀ ω, Continuous fun t ↦ Z' t ω :=
    continuous_ite_mem_const N x₀ (fun t ω ↦ Y' t ω + (ℓPos t ω - ℓNeg t ω)) fun _ hω ↦
      (not_not.mp fun hc ↦ hω (Or.inl (hN'_sub hc))).1.add
        ((twoBarrierBadSet_good hsol fun h ↦ hω (Or.inr h)).2.2.1.sub
          (twoBarrierBadSet_good hsol fun h ↦ hω (Or.inr h)).2.2.2.1)
  have hZc_cont : ∀ ω, Continuous fun t ↦ Zc t ω :=
    continuous_ite_mem_const bad x₀ (fun t ω ↦ Y t ω + (ℓPos t ω - ℓNeg t ω)) fun _ hω ↦
      (twoBarrierBadSet_good hsol hω).1.add
        ((twoBarrierBadSet_good hsol hω).2.2.1.sub (twoBarrierBadSet_good hsol hω).2.2.2.1)
  have hZ'_sa : StronglyAdapted ℱ Z' := fun t ↦
    StronglyMeasurable.ite (ℱ.mono zero_le _ hN_ℱ0) stronglyMeasurable_const
      ((hY'_ito.stronglyAdapted_X t).add
        ((hsol.stronglyAdapted_ℓPos t).sub (hsol.stronglyAdapted_ℓNeg t)))
  have hZc_sa : StronglyAdapted ℱ Zc := fun t ↦
    StronglyMeasurable.ite (ℱ.mono zero_le _ hbad_ℱ0) stronglyMeasurable_const
      ((hsol.isItoProcess.stronglyAdapted_X t).add
        ((hsol.stronglyAdapted_ℓPos t).sub (hsol.stronglyAdapted_ℓNeg t)))
  have hZ'_0 : ∀ ω, Z' 0 ω = x₀ := fun ω ↦ by
    by_cases hω : ω ∈ N
    · simp [Z', hω]
    · have hg' := not_not.mp fun hc ↦ hω (Or.inl (hN'_sub hc))
      have hg := twoBarrierBadSet_good hsol fun h ↦ hω (Or.inr h)
      simp only [Z', hω, ↓reduceIte, hg'.2.1, hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hx_proj]
  have hZc_mem : ∀ s ω, Zc s ω ∈ Icc α β := fun s ω ↦ by
    by_cases hω : ω ∈ bad
    · simpa [Zc, hω] using hx₀_mem
    · have hg := twoBarrierBadSet_good hsol hω
      rw [show Zc s ω = X s ω from by
        dsimp only [Zc]; simp only [hω, ↓reduceIte]; rw [hg.2.2.2.2.2.1 s]; ring]
      exact hg.2.2.2.2.2.2.1 s
  let R : ℕ → ℝ := fun n ↦ max |α| |β| + (n : ℝ) + 1
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ Function.hittingAfter (Z' · ω) (Ioo (-R n) (R n))ᶜ 0
  have hτ_stop : ∀ n, IsStoppingTime ℱ (τ n) := fun n ↦
    MeasureTheory.Adapted.isStoppingTime_hittingAfter_compl_of_isOpen
      (fun t ↦ (hZ'_sa t).measurable) hZ'_cont isOpen_Ioo 0
  have h_le_R (n : ℕ) {y : ℝ} (hy : y ∈ Icc α β) : |y| < R n := by
    have : |y| ≤ max |α| |β| := abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le α).trans hy.1),
        hy.2.trans ((le_abs_self β).trans (le_max_right _ _))⟩
    dsimp only [R]; linarith
  have hD_zero : ∀ n : ℕ, stoppedProcess Y' (τ n) - stoppedProcess Y (τ n) ≡ᵐ[P] 0 := fun n ↦ by
    have hRn : -R n < R n := by linarith [abs_nonneg x₀, h_le_R n hx₀_mem]
    have hZ'_le : ∀ {s : ℝ≥0} {ω : Ω}, (s : WithTop ℝ≥0) ≤ τ n ω → |Z' s ω| ≤ R n :=
      fun hsτ ↦ abs_le.mpr ((hZ'_cont _).mem_Icc_of_le_hittingAfter_compl_Ioo zero_le
        (by rw [hZ'_0]; exact abs_le.mp (h_le_R n hx₀_mem).le) hsτ)
    obtain ⟨K, hK, hb_lip, hσ_lip⟩ := lipschitz_on_Icc_of_contDiffOn
      (hb.contDiffOn (s := Icc (-R n) (R n))) (hσ.contDiffOn (s := Icc (-R n) (R n)))
    obtain ⟨hb_cont, hb_glip, Mb, hMb, hb_bdd⟩ := exists_bound_clamp_of_lipschitz hRn hK hb_lip
    obtain ⟨hσ_cont, hσ_glip, Mσ, hMσ, hσ_bdd⟩ := exists_bound_clamp_of_lipschitz hRn hK hσ_lip
    let clamp : (ℝ → ℝ) → ℝ → ℝ := fun f y ↦ f (Set.projIcc (-R n) (R n) hRn.le y : ℝ)
    let mkS : (ℝ → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
      fun f Z t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then f (Z t ω) else 0
    have hb_int {Z} (hZ : IsStronglyPredictable ℱ Z) :
        ∀ ω t, IntegrableOn (fun s ↦ mkS (clamp b) Z s ω) (Ioc 0 t) nnvolume :=
      integrableOn_of_stronglyPredictable_bound
        ((isStronglyPredictable_comp_of_continuous hZ hb_cont).ite_le (hτ_stop n)) fun s ω ↦ by
          dsimp only [mkS, clamp]; split_ifs; exacts [hb_bdd _, by rw [abs_zero]; exact hMb]
    have hσ_bi {Z} (hZ : IsStronglyPredictable ℱ Z) : BrownianIntegrable ℱ P (mkS (clamp σ) Z) :=
      brownianIntegrable_of_bound
        ((isStronglyPredictable_comp_of_continuous hZ hσ_cont).ite_le (hτ_stop n)) fun t ω ↦ by
          dsimp only [mkS, clamp]; split_ifs; exacts [hσ_bdd _, by rw [abs_zero]; exact hMσ]
    have hZ'_sp := hZ'_sa.isStronglyPredictable_of_continuous hZ'_cont
    have hZc_sp := hZc_sa.isStronglyPredictable_of_continuous hZc_cont
    have hH'_bi := hσ_bi hZ'_sp; have hH₀_bi := hσ_bi hZc_sp
    have hY'_stop := hY'_ito.stoppedProcess (hτ_stop n)
    have hY_stop := hsol.isItoProcess.stoppedProcess (hτ_stop n)
    have h_agree (X₀ Z₀ : ℝ≥0 → Ω → ℝ)
        (h_pt : ∀ {ω}, ω ∉ N → ∀ {s : ℝ≥0}, 0 < s →
          X₀ s ω = Z₀ s ω ∧ ((s : WithTop ℝ≥0) ≤ τ n ω → Z₀ s ω ∈ Icc (-R n) (R n))) :
        (LocallyBrownianIntegrable ℱ P (mkS σ X₀) → IsStronglyPredictable ℱ Z₀ →
          hW.localItoIntegral (mkS σ X₀) ≡ᵐ[P] hW.itoIntegral (mkS (clamp σ) Z₀)) ∧
        ∀ {ω}, ω ∉ N → ∀ t : ℝ≥0, (∫ s in Ioc 0 t, mkS b X₀ s ω ∂nnvolume) =
          ∫ s in Ioc 0 t, mkS (clamp b) Z₀ s ω ∂nnvolume :=
      ⟨fun hL hZ_sp ↦ (hW.localItoIntegral_congr_indist hcW hL
          ((isStronglyPredictable_comp_of_continuous hZ_sp hσ_cont).ite_le (hτ_stop n))
          fun _ ↦ hN_ae.mono fun ω hω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            obtain ⟨hX, hZm⟩ := h_pt hω hs.1; dsimp only [mkS, clamp]; split_ifs with hle
            · rw [hX, Set.projIcc_of_mem hRn.le (hZm hle)]
            · rfl).trans (hW.localItoIntegral_eq_itoIntegral_indist hcW (hσ_bi hZ_sp)),
        fun hω t ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          obtain ⟨hX, hZm⟩ := h_pt hω hs.1; dsimp only [mkS, clamp]; split_ifs with hle
          · rw [hX, Set.projIcc_of_mem hRn.le (hZm hle)]
          · rfl⟩
    obtain ⟨hloc'₀, h1_eq⟩ := h_agree X' Z' fun {ω} hω {s} hs ↦ ⟨by
      have h2 : ω ∉ twoBarrierBadSet hsol := fun h ↦ hω (Or.inr h)
      rw [(not_not.mp fun hc ↦ hω (Or.inl (hN'_sub hc))).2.2 s]
      dsimp only [Z']; simp only [cagladTwoBarrierControl, hω, h2, hs.ne', ↓reduceIte],
      fun hle ↦ abs_le.mp (hZ'_le hle)⟩
    obtain ⟨hloc₀₀, h2_eq⟩ := h_agree X Zc fun {ω} hω {s} _ ↦ ⟨by
      have h2 : ω ∉ bad := fun h ↦ hω (Or.inr h)
      dsimp only [Zc]; simp only [h2, ↓reduceIte]
      rw [(twoBarrierBadSet_good hsol h2).2.2.2.2.2.1 s]; ring,
      fun _ ↦ abs_le.mp (h_le_R n (hZc_mem s ω)).le⟩
    let D := stoppedProcess Y' (τ n) - stoppedProcess Y (τ n)
    have hD_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω :=
      (hY'_stop.ae_continuous_X.and hY_stop.ae_continuous_X).mono fun _ ⟨c1, c2⟩ ↦ c1.sub c2
    have hD_eq : ∀ᵐ ω ∂P, ∀ t, D t ω =
        (∫ s in Ioc 0 t, (mkS (clamp b) Z' s ω - mkS (clamp b) Zc s ω) ∂nnvolume) +
          hW.itoIntegral (mkS (clamp σ) Z' - mkS (clamp σ) Zc) t ω := by
      filter_upwards [hN_ae, hY'_stop.eq_indist, hY_stop.eq_indist,
        hloc'₀ hY'_stop.locallyBrownianIntegrable_diff hZ'_sp,
        hloc₀₀ hY_stop.locallyBrownianIntegrable_diff hZc_sp,
        hW.itoIntegral_sub_indist hcW hH'_bi hH₀_bi] with ω hω e1 e2 hl1 hl2 hsub t
      have h0' : stoppedProcess Y' (τ n) 0 ω = x := by
        rw [stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
        exact (not_not.mp fun hc ↦ hω (Or.inl (hN'_sub hc))).2.1
      have h0 : stoppedProcess Y (τ n) 0 ω = x := by
        rw [stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
        exact (twoBarrierBadSet_good hsol (fun h ↦ hω (Or.inr h))).2.2.2.2.1
      change stoppedProcess Y' (τ n) t ω - stoppedProcess Y (τ n) t ω = _
      rw [e1 t, e2 t, h0', h0]; dsimp only [Pi.sub_apply] at hsub ⊢
      rw [hl1 t, hl2 t, hsub t, integral_sub (hb_int hZ'_sp ω t) (hb_int hZc_sp ω t),
        ← h1_eq hω t, ← h2_eq hω t]
      dsimp only [mkS]; ring
    have hZ_sup : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ n ω →
        |Z' s ω - Zc s ω| ≤ sSup ((fun q ↦ |D q ω|) '' Icc 0 s) := by
      filter_upwards [hN_ae, hD_cont] with ω hω hcD s hle
      rw [show Z' s ω - Zc s ω = D s ω by
        dsimp only [D, Pi.sub_apply, Z', Zc]
        simp only [hω, show ω ∉ bad from fun h ↦ hω (Or.inr h), ↓reduceIte,
          stoppedProcess_eq_of_le hle]; ring]
      exact le_csSup (isCompact_Icc.image hcD.abs).bddAbove ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
    have hsSup_nn {ω : Ω} (hcD : Continuous fun q ↦ D q ω) (s : ℝ≥0) :
        0 ≤ sSup ((fun q ↦ |D q ω|) '' Icc 0 s) :=
      (abs_nonneg (D 0 ω)).trans
        (le_csSup (isCompact_Icc.image hcD.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    exact indist_zero_of_ito_diff_sSup hW hcW
      (hY'_stop.stronglyAdapted_X.sub hY_stop.stronglyAdapted_X) hD_cont hH'_bi hH₀_bi
      (hb_int hZ'_sp) (hb_int hZc_sp) K K (2 * Mb) hK (by positivity)
      hD_eq (fun s ω ↦ (abs_sub _ _).trans (by
        dsimp only [mkS, clamp]; split_ifs
        exacts [by linarith [hb_bdd (Z' s ω), hb_bdd (Zc s ω)], by rw [abs_zero]; linarith]))
      ((hD_cont.and hZ_sup).mono fun ω ⟨hcD, hZs⟩ s ↦ by
        dsimp only [mkS, clamp]; split_ifs with hle
        exacts [(hb_glip _ _).trans (mul_le_mul_of_nonneg_left (hZs s hle) hK),
          by rw [sub_self, abs_zero]; exact mul_nonneg hK (hsSup_nn hcD s)])
      ((hD_cont.and hZ_sup).mono fun ω ⟨hcD, hZs⟩ s ↦ by
        dsimp only [mkS, clamp]; split_ifs with hle
        exacts [(hσ_glip _ _).trans (mul_le_mul_of_nonneg_left (hZs s hle) hK),
          by rw [sub_self, abs_zero]; exact mul_nonneg hK (hsSup_nn hcD s)])
  have hY'_eq_Y : Y' ≡ᵐ[P] Y := by
    filter_upwards [ae_all_iff.mpr hD_zero] with ω hω t
    obtain ⟨n, hn⟩ := ((hZ'_cont ω).eventually_lt_hittingAfter_compl
      (U := fun n ↦ Ioo (-R n) (R n)) (fun _ ↦ isOpen_Ioo)
      (fun m n hmn y hy ↦ by
        have : R m ≤ R n := by dsimp only [R]; gcongr
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun s ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt |Z' s ω|
        refine ⟨n, abs_lt.mp (hn.trans_le ?_)⟩
        have : 0 ≤ max |α| |β| := le_max_of_le_left (abs_nonneg α)
        dsimp only [R]; linarith) t).exists
    have hz := hω n t; dsimp only [Pi.sub_apply, Pi.zero_apply] at hz
    have hτn : (t : WithTop ℝ≥0) ≤ τ n ω := hn.le
    rwa [stoppedProcess_eq_of_le hτn, stoppedProcess_eq_of_le hτn, sub_eq_zero] at hz
  have hY'_drv : Y' ≡ᵐ[P] cagladTwoBarrierDriver hsol :=
    hY'_eq_Y.trans (cagladTwoBarrierDriver_ae_eq hsol).symm
  exact ⟨(hX'_eq.and hY'_drv).mono fun ω ⟨heq, hdrv⟩ t ↦ by
    dsimp only at heq; rw [heq t, cagladTwoBarrierState_apply, hdrv t], hY'_drv⟩

end

end CagladControlAndC1Uniqueness

section Witness

/-- Non-vacuity witness for `ProbabilityTheory.cagladTwoBarrierControl` and its unconstrained
`Itô` representation on `ProbabilityTheory.SingleWienerSpace`. -/
theorem exists_cagladTwoBarrierControl_brownian :
    let ℱ := singleWienerFiltration.ambientNullAugmentation stdWienerInfinitePi
    ∃ (X Y ℓPos ℓNeg : ℝ≥0 → SingleWienerSpace → ℝ)
      (hsol : IsTwoBarrierReflectedSDESolution ℱ gluedWienerProcess stdWienerInfinitePi
        (-1) 1 (fun _ ↦ 0) (fun _ ↦ 1) (-2) X Y ℓPos ℓNeg),
      IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi (cagladTwoBarrierDriver hsol)
        (fun _ _ ↦ 0) (fun _ _ ↦ 1) ∧
      ∀ᵐ ω ∂stdWienerInfinitePi,
        cagladJumpPos (fun t ↦ cagladTwoBarrierControl hsol t ω) 0 = 1 := by
  let ℱ := singleWienerFiltration.ambientNullAugmentation stdWienerInfinitePi
  have hnull : ∀ s : Set SingleWienerSpace, MeasurableSet s → stdWienerInfinitePi s = 0 →
      MeasurableSet[ℱ 0] s := fun _ hs hP ↦
    Filtration.measurableSet_ambientNullAugmentation_of_null _ _ 0 hs hP
  obtain ⟨X, Y, ℓPos, ℓNeg, hsol⟩ := exists_isTwoBarrierReflectedSDESolution
    isFilteredPreBrownianReal_singleGluedWiener.ambientNullAugmentation
    (.of_forall continuous_gluedWienerProcess) (K := 0) (α := -1) (β := 1)
    (b := fun _ ↦ 0) (σ := fun _ ↦ 1) (by norm_num) le_rfl
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (-2)
  exact ⟨X, Y, ℓPos, ℓNeg, hsol, isItoProcess_cagladTwoBarrierDriver hsol hnull,
    (cagladJumpPos_cagladTwoBarrierControl_zero hsol).mono fun _ h ↦ by rw [h]; norm_num⟩

end Witness

end ProbabilityTheory
