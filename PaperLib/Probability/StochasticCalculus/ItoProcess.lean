module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Uniform

/-!
# `L²` Brownian Itô Processes, Expectation Product Rules, and Increment Orthogonality

Scalar real-valued `L²` Brownian Itô processes on raw filtrations, together with expectation
product rules, conditional `L²` contraction, and Brownian increment orthogonality identities.

## Main declarations

* `TauCeti.Probability.integral_timeMeasure_eq_setIntegral`
* `ProbabilityTheory.IsBrownianItoProcess`, `isBrownianItoProcess_iff`,
  `IsBrownianItoProcess.indist`
* `TauCeti.Probability.IsFilteredPreBrownianReal.itoProcess`, `isBrownianItoProcess_itoProcess`
* `ProbabilityTheory.IsBrownianItoProcess.add`, `sub`, `const_mul`, `memLp`, `sub_ae_eq`,
  `integral_eq`, `condExp_sub_ae_eq`, `memLp_sSup_abs_Icc`, `integral_sq_sSup_abs_Icc_le`,
  `integral_mul_eq`, `integral_mul_det_eq`
* `MeasureTheory.integral_sq_sub_condExp_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_brownian_sub_mul_itoIntegral_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_mul_brownian_sub_mul_itoIntegral_sub`
* `ProbabilityTheory.exists_nontrivial_isBrownianItoProcess`,
  `ProbabilityTheory.exists_nontrivial_not_isBrownianItoProcess`

## References

* Manfen An, Rui Gao, Yanqing Wang, *Minimal norm control problems for linear mean-field control
  systems*, arXiv:2610.17825 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability

/-- Integrating `f : ℝ≥0 → ℝ` against `timeMeasure t` equals integrating `s ↦ f s.toNNReal`
against Lebesgue measure on `Set.Ioc (0 : ℝ) t`. -/
theorem integral_timeMeasure_eq_setIntegral (t : ℝ≥0) (f : ℝ≥0 → ℝ) :
    ∫ s, f s ∂(timeMeasure t) = ∫ s in Set.Ioc (0 : ℝ) t, f s.toNNReal := by
  rw [← map_coe_timeMeasure t, NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

end TauCeti.Probability

section PrivateHelpers

private lemma timeMeasure_eq_restrict_nnvolume (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by rw [timeMeasure_def, nnvolume_def]

private lemma ae_timeMeasure_le (t : ℝ≥0) : ∀ᵐ u ∂(timeMeasure t), u ≤ t := by
  rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2

private lemma timeMeasure_restrict_Iic {t s : ℝ≥0} (hs : s ≤ t) :
    (timeMeasure t).restrict (Set.Iic s) = timeMeasure s := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s by
      ext u; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs⟩⟩,
    ← timeMeasure_def]

private lemma timeMeasure_restrict_Iio {t s : ℝ≥0} (hs : s ≤ t) :
    (timeMeasure t).restrict (Set.Iio s) = timeMeasure s := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Iio,
    show Set.Iio s ∩ Set.Ioc 0 t = Set.Ioo 0 s by
      ext u; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs⟩⟩,
    ← nnvolume_def, restrict_Ioo_eq_restrict_Ioc, nnvolume_def, ← timeMeasure_def]

private lemma timeMeasure_sub_eq_setIntegral {s t : ℝ≥0} (hst : s ≤ t) {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) :
    (∫ u, f u ∂(timeMeasure t)) - ∫ u, f u ∂(timeMeasure s) =
      ∫ u in Set.Ioc s t, f u ∂(timeMeasure t) := by
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc zero_le le_rfl
  rw [timeMeasure_eq_restrict_nnvolume t, timeMeasure_eq_restrict_nnvolume s,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
    ← Ioc_union_Ioc_eq_Ioc zero_le hst,
    setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s) (h2 : _ ∈ Ioc s t) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hst)) (hf.mono_set hsub),
    add_sub_cancel_left]

private lemma memLp_integral_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ≥0 → Ω → ℝ}
    (hb : BrownianIntegrable ℱ P b) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s, b s ω ∂(timeMeasure t)) 2 P ∧
      ∫ ω, (∫ s, b s ω ∂(timeMeasure t)) ^ 2 ∂P ≤
        (t : ℝ) * ∫ p, (b p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have hb2 := hb.memLp_timeMeasure t
  have hmeas : StronglyMeasurable (fun ω ↦ ∫ s, b s ω ∂(timeMeasure t)) := by
    simp_rw [timeMeasure_eq_restrict_nnvolume]
    exact ((isStronglyPredictable_integral_Ioc hb.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hpoint : ∀ᵐ ω ∂P,
      (∫ s, b s ω ∂(timeMeasure t)) ^ 2 ≤ (t : ℝ) * ∫ s, (b s ω) ^ 2 ∂(timeMeasure t) := by
    filter_upwards [ae_sq_integral_abs_mul_le_itoQuadVar hb.locallyBrownianIntegrable
      h1_bi.locallyBrownianIntegrable] with ω hkw
    have hstep := hkw (zero_le : (0 : ℝ≥0) ≤ t)
    simp only [sub_zero, Pi.one_apply, mul_one, itoQuadVar_apply, one_pow, integral_const,
      Measure.real, timeMeasure_zero, integral_zero_measure, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.toReal_zero, timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul,
      ← timeMeasure_eq_restrict_nnvolume] at hstep
    have hn : |∫ s, b s ω ∂(timeMeasure t)| ≤ ∫ s, |b s ω| ∂(timeMeasure t) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ b s ω)
    linarith [sq_abs (∫ s, b s ω ∂(timeMeasure t)), pow_le_pow_left₀ (abs_nonneg _) hn 2]
  have hrhs_int := hb2.integrable_sq.integral_prod_right.const_mul (t : ℝ)
  have hsq_int : Integrable (fun ω ↦ (∫ s, b s ω ∂(timeMeasure t)) ^ 2) P :=
    Integrable.mono' hrhs_int (hmeas.pow 2).aestronglyMeasurable
      (hpoint.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hsq_int,
    (integral_mono_ae hsq_int hrhs_int hpoint).trans_eq ((integral_const_mul _ _).trans
      (congrArg ((t : ℝ) * ·) (integral_prod_symm _ hb2.integrable_sq).symm))⟩

private lemma integral_prod_integral_timeMeasure_eq {t : ℝ≥0} {f g : ℝ≥0 → ℝ}
    (hf : Integrable f (timeMeasure t)) (hg : Integrable g (timeMeasure t)) :
    (∫ s, f s ∂(timeMeasure t)) * (∫ u, g u ∂(timeMeasure t)) =
      ∫ s, ((∫ u, f u ∂(timeMeasure s)) * g s + f s * (∫ u, g u ∂(timeMeasure s)))
        ∂(timeMeasure t) := by
  let μ := timeMeasure t; have hfg := hf.mul_prod hg
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {q | q.1 ≤ q.2}; let S₂ : Set (ℝ≥0 × ℝ≥0) := {q | q.2 < q.1}
  have hm₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hm₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hL : (fun s ↦ ∫ u, (S₁.indicator fun q ↦ f q.1 * g q.2) (u, s) ∂μ) =ᵐ[μ]
      fun s ↦ (∫ u, f u ∂(timeMeasure s)) * g s := (ae_timeMeasure_le t).mono fun s hs ↦ by
    dsimp only; rw [show (fun u ↦ (S₁.indicator fun q ↦ f q.1 * g q.2) (u, s)) =
        (Iic s).indicator (fun u ↦ f u * g s) by ext u; by_cases h : u ≤ s <;> simp [S₁, h],
      integral_indicator measurableSet_Iic, integral_mul_const, timeMeasure_restrict_Iic hs]
  have hR : (fun s ↦ ∫ u, (S₂.indicator fun q ↦ f q.1 * g q.2) (s, u) ∂μ) =ᵐ[μ]
      fun s ↦ f s * (∫ u, g u ∂(timeMeasure s)) := (ae_timeMeasure_le t).mono fun s hs ↦ by
    dsimp only; rw [show (fun u ↦ (S₂.indicator fun q ↦ f q.1 * g q.2) (s, u)) =
        (Iio s).indicator (fun u ↦ f s * g u) by ext u; by_cases h : u < s <;> simp [S₂, h],
      integral_indicator measurableSet_Iio, integral_const_mul, timeMeasure_restrict_Iio hs]
  have hsplit : (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) =
      S₁.indicator (fun q ↦ f q.1 * g q.2) + S₂.indicator (fun q ↦ f q.1 * g q.2) := by
    ext p; by_cases hp : p.1 ≤ p.2 <;> simp [S₁, S₂, hp, not_lt.mpr, lt_of_not_ge]
  rw [← integral_prod_mul f g, hsplit, integral_add' (hfg.indicator hm₁) (hfg.indicator hm₂),
    integral_prod_symm _ (hfg.indicator hm₁), integral_congr_ae hL,
    integral_prod _ (hfg.indicator hm₂), integral_congr_ae hR,
    ← integral_add ((hfg.indicator hm₁).integral_prod_right.congr hL)
      ((hfg.indicator hm₂).integral_prod_left.congr hR)]

private lemma ae_prod_of_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} (hind : X ≡ᵐ[P] Y) (t : ℝ≥0) :
    Function.uncurry X =ᵐ[(timeMeasure t).prod P] Function.uncurry Y :=
  (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨u, _⟩ h ↦ h u

private lemma integral_det_ibp_Ioc {f f' h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {g₀ : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s)
    (hf' : ContinuousOn f' (Set.Icc 0 t)) (hh : IntegrableOn h (Set.Ioc 0 t) volume) :
    f t * (g₀ + ∫ u in Set.Ioc 0 t, h u) - f 0 * g₀ =
      ∫ s in Set.Ioc 0 t, (f' s * (g₀ + ∫ u in Set.Ioc 0 s, h u) + f s * h s) := by
  have hh_int : IntervalIntegrable h volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hh
  have hc0 : (0 : ℝ) ∈ Set.uIcc 0 t := left_mem_uIcc
  have hf_ac : AbsolutelyContinuousOnInterval f 0 t := by
    refine ((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((hf'.intervalIntegrable_of_Icc ht).absolutelyContinuousOnInterval_intervalIntegral
        hc0)).congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hsub : Set.Icc 0 s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
    dsimp only [Pi.add_apply]
    linarith [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (ContinuousOn.mono (fun x hx ↦ (hf x hx).continuousWithinAt) hsub)
      (fun x hx ↦ ((hf x (hsub (Set.Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le hs.2))).hasDerivWithinAt)
      ((hf'.mono hsub).intervalIntegrable_of_Icc hs.1)]
  let g_ivl : ℝ → ℝ := fun s ↦ g₀ + ∫ u in (0 : ℝ)..s, h u
  have hg_ac : AbsolutelyContinuousOnInterval g_ivl 0 t :=
    (LipschitzWith.const g₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hh_int.absolutelyContinuousOnInterval_intervalIntegral hc0)
  have hibp := (hf_ac.integral_deriv_mul_eq_sub hg_ac).symm
  rw [show g_ivl 0 = g₀ by simp [g_ivl],
    show g_ivl t = g₀ + ∫ u in Set.Ioc 0 t, h u by simp [g_ivl, intervalIntegral.integral_of_le ht],
    intervalIntegral.integral_of_le ht] at hibp
  refine hibp.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (IntervalIntegrable.ae_hasDerivAt_integral hh_int),
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ s ∂volume, s ≠ t),
    ae_restrict_mem measurableSet_Ioc] with s hd_g hne hs
  have hs_oo : s ∈ Set.Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
  rw [((hf s (Set.Ioo_subset_Icc_self hs_oo)).hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)).deriv,
    ((hd_g (by rw [uIcc_of_le ht]; exact ⟨hs.1.le, hs.2⟩) 0 hc0).const_add g₀).deriv,
    show g_ivl s = g₀ + ∫ u in Set.Ioc 0 s, h u by
      simp [g_ivl, intervalIntegral.integral_of_le hs.1.le]]

end PrivateHelpers

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsBrownianItoProcess hW X₀ b σ X` characterizes `X : ℝ≥0 → Ω → ℝ` as a continuous, strongly
`ℱ`-adapted `L²` Brownian Itô process driven by `W` with initial value `X₀`, drift `b`, and
diffusion `σ`: `X_t = X_0 + ∫₀^t b_s ds + ∫₀^t σ_s dW_s` (`P`-a.s. for each `t : ℝ≥0`). -/
def IsBrownianItoProcess {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ) (b σ X : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
    BrownianIntegrable ℱ P b ∧ BrownianIntegrable ℱ P σ ∧
    StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦ X₀ ω + (∫ s, b s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω

/-- Definitional `↔` characterization of `IsBrownianItoProcess`. -/
@[simp, grind =]
theorem isBrownianItoProcess_iff {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} :
    IsBrownianItoProcess hW X₀ b σ X ↔
      StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
        BrownianIntegrable ℱ P b ∧ BrownianIntegrable ℱ P σ ∧
        StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
          X₀ ω + (∫ s, b s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω :=
  Iff.rfl

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section ItoProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Canonical continuous adapted `L²` Brownian Itô process with initial value `X₀`, drift `b`, and
diffusion `σ`: `X_t(ω) = X₀(ω) + ∫ s, b s ω ∂(timeMeasure t) + hW.itoIntegral σ t ω`. -/
def itoProcess (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ)
    (b σ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ ω + (∫ s, b s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω

/-- Definitional unfolding lemma for `IsFilteredPreBrownianReal.itoProcess`. -/
theorem itoProcess_def (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ) (b σ : ℝ≥0 → Ω → ℝ) :
    hW.itoProcess X₀ b σ = fun t ω ↦
      X₀ ω + (∫ s, b s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω := by rfl

/-- Pointwise evaluation of `IsFilteredPreBrownianReal.itoProcess`. -/
@[simp, grind =]
theorem itoProcess_apply (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ)
    (b σ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    hW.itoProcess X₀ b σ t ω =
      X₀ ω + (∫ s, b s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω := by rfl

/-- `hW.itoProcess X₀ b σ` satisfies `IsBrownianItoProcess hW X₀ b σ`. -/
theorem isBrownianItoProcess_itoProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ≥0 → Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P)
    (hb : BrownianIntegrable ℱ P b) (hσ : BrownianIntegrable ℱ P σ) :
    IsBrownianItoProcess hW X₀ b σ (hW.itoProcess X₀ b σ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hconv (t : ℝ≥0) (ω : Ω) : ∫ s, b s ω ∂(timeMeasure t) = ∫ s in Ioc 0 t, b s ω ∂nnvolume :=
    congrArg (fun μ ↦ ∫ s, b s ω ∂μ) (timeMeasure_eq_restrict_nnvolume t)
  have hA_sa : StronglyAdapted ℱ (fun t ω ↦ ∫ s, b s ω ∂(timeMeasure t)) := by
    simp_rw [hconv]
    exact (isStronglyPredictable_integral_Ioc hb.isStronglyPredictable).stronglyAdapted
  have hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ∫ s, b s ω ∂(timeMeasure t)) :=
    hb.locallyBrownianIntegrable.ae_integrableOn.mono fun ω hω ↦ by
      simp_rw [hconv]; exact continuous_integral_Ioc_of_forall_integrable hω
  exact ⟨hX₀, hX₀₂, hb, hσ, fun t ↦
    ((hX₀.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))).add (hA_sa t)).add
      ((hW.isStronglyPredictable_itoIntegral hc hσ).stronglyAdapted t),
    (hA_cont.and (hW.ae_continuous_itoIntegral hc hσ)).mono fun _ ⟨hAω, hMω⟩ ↦
      (continuous_const.add hAω).add hMω, fun _ ↦ EventuallyEq.rfl⟩

end ItoProcess
end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory.IsBrownianItoProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
  {X₀ Y₀ : Ω → ℝ} {b σ b₁ σ₁ b₂ σ₂ X Y : ℝ≥0 → Ω → ℝ}

/-- Extract initial `ℱ 0`-measurability from `IsBrownianItoProcess`. -/
theorem stronglyMeasurable_init (h : IsBrownianItoProcess hW X₀ b σ X) :
    StronglyMeasurable[ℱ 0] X₀ := h.1

/-- Extract initial `L²(P)` membership from `IsBrownianItoProcess`. -/
theorem memLp_init (h : IsBrownianItoProcess hW X₀ b σ X) : MemLp X₀ 2 P := h.2.1

/-- Extract `BrownianIntegrable` for the drift from `IsBrownianItoProcess`. -/
theorem brownianIntegrable_drift (h : IsBrownianItoProcess hW X₀ b σ X) :
    BrownianIntegrable ℱ P b := h.2.2.1

/-- Extract `BrownianIntegrable` for the diffusion from `IsBrownianItoProcess`. -/
theorem brownianIntegrable_diffusion (h : IsBrownianItoProcess hW X₀ b σ X) :
    BrownianIntegrable ℱ P σ := h.2.2.2.1

/-- Extract strong `ℱ`-adaptedness from `IsBrownianItoProcess`. -/
theorem stronglyAdapted (h : IsBrownianItoProcess hW X₀ b σ X) : StronglyAdapted ℱ X := h.2.2.2.2.1

/-- Extract almost-sure path continuity from `IsBrownianItoProcess`. -/
theorem ae_continuous (h : IsBrownianItoProcess hW X₀ b σ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := h.2.2.2.2.2.1

/-- Extract the fixed-time almost-sure integral decomposition from `IsBrownianItoProcess`. -/
theorem ae_eq_decomp (h : IsBrownianItoProcess hW X₀ b σ X) (t : ℝ≥0) :
    X t =ᵐ[P] fun ω ↦ X₀ ω + (∫ s, b s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω :=
  h.2.2.2.2.2.2 t

/-- **Uniqueness up to indistinguishability**: two `L²` Brownian Itô processes with the same
initial value, drift, and diffusion are `P`-indistinguishable. -/
theorem indist (h₁ : IsBrownianItoProcess hW X₀ b σ X) (h₂ : IsBrownianItoProcess hW X₀ b σ Y) :
    X ≡ᵐ[P] Y :=
  (indist_iff_forall_ae_eq h₁.ae_continuous h₂.ae_continuous).mpr
    fun t ↦ (h₁.ae_eq_decomp t).trans (h₂.ae_eq_decomp t).symm

/-- Every `X` satisfying `IsBrownianItoProcess hW X₀ b σ X` is `P`-indistinguishable from
`hW.itoProcess X₀ b σ`. -/
theorem indist_itoProcess (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) : X ≡ᵐ[P] hW.itoProcess X₀ b σ :=
  h.indist (hW.isBrownianItoProcess_itoProcess hc h.stronglyMeasurable_init h.memLp_init
    h.brownianIntegrable_drift h.brownianIntegrable_diffusion)

/-- At time `0`, `X 0` agrees `P`-almost everywhere with `X₀`. -/
theorem zero_ae_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) : X 0 =ᵐ[P] X₀ := by
  filter_upwards [h.ae_eq_decomp 0, hW.itoIntegral_zero_ae_eq hc h.brownianIntegrable_diffusion]
    with ω hX hI
  have hI0 : hW.itoIntegral σ 0 ω = 0 := hI; simpa [hI0] using hX

/-- Each marginal `X t` of an `L²` Brownian Itô process belongs to `L²(P)`. -/
theorem memLp (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (t : ℝ≥0) : MemLp (X t) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact ((h.memLp_init.add (memLp_integral_timeMeasure h.brownianIntegrable_drift t).1).add
    (hW.memLp_itoIntegral hc h.brownianIntegrable_diffusion t)).ae_eq (h.ae_eq_decomp t).symm

/-- Closure of `IsBrownianItoProcess` under addition. -/
theorem add (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsBrownianItoProcess hW X₀ b₁ σ₁ X) (h₂ : IsBrownianItoProcess hW Y₀ b₂ σ₂ Y) :
    IsBrownianItoProcess hW (X₀ + Y₀) (b₁ + b₂) (σ₁ + σ₂) (X + Y) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨h₁.stronglyMeasurable_init.add h₂.stronglyMeasurable_init,
    h₁.memLp_init.add h₂.memLp_init, h₁.brownianIntegrable_drift.add h₂.brownianIntegrable_drift,
    h₁.brownianIntegrable_diffusion.add h₂.brownianIntegrable_diffusion,
    fun t ↦ (h₁.stronglyAdapted t).add (h₂.stronglyAdapted t),
    (h₁.ae_continuous.and h₂.ae_continuous).mono fun _ ⟨c₁, c₂⟩ ↦ c₁.add c₂, fun t ↦ ?_⟩
  filter_upwards [h₁.ae_eq_decomp t, h₂.ae_eq_decomp t,
    (hW.itoIntegral_add_indist hc h₁.brownianIntegrable_diffusion
      h₂.brownianIntegrable_diffusion).ae_eq_eval t,
    h₁.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn,
    h₂.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn]
    with ω hXω hYω hIω h1i h2i
  have hIω' : hW.itoIntegral (σ₁ + σ₂) t ω =
      hW.itoIntegral σ₁ t ω + hW.itoIntegral σ₂ t ω := hIω
  change X t ω + Y t ω =
    (X₀ ω + Y₀ ω) + (∫ s, (b₁ s ω + b₂ s ω) ∂(timeMeasure t)) + hW.itoIntegral (σ₁ + σ₂) t ω
  rw [integral_add (by rw [timeMeasure_eq_restrict_nnvolume]; exact h1i t)
    (by rw [timeMeasure_eq_restrict_nnvolume]; exact h2i t), hIω', hXω, hYω]; ring

/-- Closure of `IsBrownianItoProcess` under scalar multiplication. -/
theorem const_mul (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (c : ℝ) :
    IsBrownianItoProcess hW (fun ω ↦ c * X₀ ω) (fun t ω ↦ c * b t ω) (fun t ω ↦ c * σ t ω)
      (fun t ω ↦ c * X t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨h.stronglyMeasurable_init.const_mul c, h.memLp_init.const_mul c,
    h.brownianIntegrable_drift.const_mul c, h.brownianIntegrable_diffusion.const_mul c,
    fun t ↦ (h.stronglyAdapted t).const_mul c,
    h.ae_continuous.mono fun _ hω ↦ continuous_const.mul hω, fun t ↦ ?_⟩
  filter_upwards [h.ae_eq_decomp t,
    (hW.itoIntegral_const_mul_indist hc h.brownianIntegrable_diffusion c).ae_eq_eval t]
    with ω hXω hIω
  have hIω' : hW.itoIntegral (fun s ω' ↦ c * σ s ω') t ω = c * hW.itoIntegral σ t ω := hIω
  change c * X t ω = c * X₀ ω + (∫ s, c * b s ω ∂(timeMeasure t)) +
    hW.itoIntegral (fun s ω' ↦ c * σ s ω') t ω
  rw [integral_const_mul, hIω', hXω]; ring

/-- Closure of `IsBrownianItoProcess` under subtraction. -/
theorem sub (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsBrownianItoProcess hW X₀ b₁ σ₁ X) (h₂ : IsBrownianItoProcess hW Y₀ b₂ σ₂ Y) :
    IsBrownianItoProcess hW (X₀ - Y₀) (b₁ - b₂) (σ₁ - σ₂) (X - Y) := by
  simpa only [show (X₀ + fun ω ↦ -1 * Y₀ ω) = X₀ - Y₀ by ext; simp [sub_eq_add_neg],
    show (b₁ + fun t ω ↦ -1 * b₂ t ω) = b₁ - b₂ by ext; simp [sub_eq_add_neg],
    show (σ₁ + fun t ω ↦ -1 * σ₂ t ω) = σ₁ - σ₂ by ext; simp [sub_eq_add_neg],
    show (X + fun t ω ↦ -1 * Y t ω) = X - Y by ext; simp [sub_eq_add_neg]] using
    h₁.add hc (h₂.const_mul hc (-1))

/-- **Increment formula**: for `s ≤ t`, `X t - X s` equals almost surely the drift integral over
`Set.Ioc s t` plus the Itô integral increment `I_σ(t) - I_σ(s)`. -/
theorem sub_ae_eq (h : IsBrownianItoProcess hW X₀ b σ X) {s t : ℝ≥0} (hst : s ≤ t) :
    X t - X s =ᵐ[P] fun ω ↦
      (∫ u in Set.Ioc s t, b u ω ∂(timeMeasure t)) +
        (hW.itoIntegral σ t ω - hW.itoIntegral σ s ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  filter_upwards [h.ae_eq_decomp t, h.ae_eq_decomp s,
    h.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn] with ω hXt hXs hint
  change X t ω - X s ω =
    (∫ u in Ioc s t, b u ω ∂(timeMeasure t)) + (hW.itoIntegral σ t ω - hW.itoIntegral σ s ω)
  rw [hXt, hXs, ← timeMeasure_sub_eq_setIntegral hst (hint t)]; ring

/-- **Expectation formula**: `E[X_t] = E[X₀] + ∫_{(0, t] × Ω} b_s(ω) d(ds × dP)`. -/
theorem integral_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = ∫ ω, X₀ ω ∂P + ∫ p, b p.1 p.2 ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hb1 := (h.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
  have hX0_int := h.memLp_init.integrable one_le_two
  have hA_int := (memLp_integral_timeMeasure h.brownianIntegrable_drift t).1.integrable one_le_two
  rw [integral_congr_ae (h.ae_eq_decomp t),
    integral_add (f := fun ω ↦ X₀ ω + ∫ s, b s ω ∂(timeMeasure t))
      (hX0_int.add hA_int)
      ((hW.memLp_itoIntegral hc h.brownianIntegrable_diffusion t).integrable one_le_two),
    integral_add hX0_int hA_int,
    hW.integral_itoIntegral_eq_zero hc h.brownianIntegrable_diffusion t, add_zero]
  exact congrArg (∫ ω, X₀ ω ∂P + ·) (integral_prod_symm (Function.uncurry b) hb1).symm

/-- **Conditional expectation of an increment**: for `s ≤ t`,
`P[X_t - X_s | ℱ_s] =ᵐ[P] P[∫_{(s, t]} b_u du | ℱ_s]`. -/
theorem condExp_sub_ae_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) {s t : ℝ≥0} (hst : s ≤ t) :
    P[X t - X s | ℱ s] =ᵐ[P]
      P[fun ω ↦ ∫ u in Set.Ioc s t, b u ω ∂(timeMeasure t) | ℱ s] := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM := hW.martingale_itoIntegral hc h.brownianIntegrable_diffusion
  have hAst_int : Integrable (fun ω ↦ ∫ u in Ioc s t, b u ω ∂(timeMeasure t)) P :=
    (((memLp_integral_timeMeasure h.brownianIntegrable_drift t).1.integrable one_le_two).sub
      ((memLp_integral_timeMeasure h.brownianIntegrable_drift s).1.integrable one_le_two)).congr
      (h.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn.mono fun _ hint ↦
        timeMeasure_sub_eq_setIntegral hst (hint t))
  filter_upwards [condExp_congr_ae (h.sub_ae_eq hst),
    condExp_add hAst_int ((hM.integrable t).sub (hM.integrable s)) (ℱ s),
    MeasureTheory.condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s), hM.condExp_ae_eq hst]
    with ω h1 h2 h3 h4
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)] at h3
  have h2' : P[(fun ω ↦ ∫ u in Ioc s t, b u ω ∂(timeMeasure t)) +
      (hW.itoIntegral σ t - hW.itoIntegral σ s) | ℱ s] ω = _ := h2
  rw [h1]; change P[(fun ω ↦ ∫ u in Ioc s t, b u ω ∂(timeMeasure t)) +
    (hW.itoIntegral σ t - hW.itoIntegral σ s) | ℱ s] ω = _
  rw [h2', Pi.add_apply]; simp only [Pi.sub_apply] at h3; linarith

private lemma memLp_and_integral_sq_sSup_abs_Icc_le (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) 2 P ∧
      ∫ ω, (sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        3 * ∫ ω, X₀ ω ^ 2 ∂P + 3 * (T : ℝ) * ∫ p, b p.1 p.2 ^ 2 ∂((timeMeasure T).prod P) +
          12 * ∫ p, σ p.1 p.2 ^ 2 ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let B : Ω → ℝ := fun ω ↦ ∫ s, |b s ω| ∂(timeMeasure T)
  let S_M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral σ t ω|) '' Set.Icc 0 T)
  let S_X : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)
  have heq_abs : Function.uncurry (fun s ω ↦ |b s ω|) = fun p ↦ ‖Function.uncurry b p‖ := by
    ext ⟨_, _⟩; simp
  have hB := memLp_integral_timeMeasure (ℱ := ℱ) (P := P)
    ⟨by change StronglyMeasurable[ℱ.predictable] _; rw [heq_abs]
        exact h.brownianIntegrable_drift.isStronglyPredictable.norm,
      fun t ↦ by rw [heq_abs]; exact (h.brownianIntegrable_drift.memLp t).norm⟩ T
  have hB_sq : ∫ ω, B ω ^ 2 ∂P ≤ (T : ℝ) * ∫ p, (b p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
    simpa only [B, sq_abs] using hB.2
  have hSM_lp := hW.memLp_sSup_abs_itoIntegral hc h.brownianIntegrable_diffusion T
  have hSM_sq := hW.integral_sq_sSup_abs_itoIntegral_le hc h.brownianIntegrable_diffusion T
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  have : Countable D := hDc.to_subtype
  have hSX_ae_meas : AEStronglyMeasurable S_X P :=
    (Measurable.iSup fun d : D ↦ ((h.stronglyAdapted d.val.val).mono (ℱ.le _)).norm.measurable)
      |>.aestronglyMeasurable.congr (h.ae_continuous.mono fun ω hcX ↦ by
        dsimp only [S_X]; rw [Set.image_eq_range, sSup_range]
        exact hDd.ciSup' (hcX.abs.comp continuous_subtypeVal))
  have hpoint : ∀ᵐ ω ∂P, 0 ≤ S_X ω ∧ S_X ω ≤ |X₀ ω| + B ω + S_M ω := by
    filter_upwards [h.indist_itoProcess hc, h.ae_continuous,
      hW.ae_continuous_itoIntegral hc h.brownianIntegrable_diffusion,
      h.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn]
      with ω hindω hcX hcM hint
    refine ⟨(abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcX.abs).bddAbove
        ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩), csSup_le ⟨|X 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hn : |∫ s, b s ω ∂(timeMeasure t)| ≤ ∫ s, |b s ω| ∂(timeMeasure t) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ b s ω)
    have hAt_le : |∫ s, b s ω ∂(timeMeasure t)| ≤ B ω := hn.trans (by
      dsimp only [B]; rw [timeMeasure_eq_restrict_nnvolume t, timeMeasure_eq_restrict_nnvolume T]
      exact setIntegral_mono_set (by simpa [IntegrableOn, Real.norm_eq_abs] using (hint T).norm)
        (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ hs ↦ Ioc_subset_Ioc_right ht.2 hs))
    have hMt_le := le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨t, ht, rfl⟩
    have hXt_eq : X t ω = X₀ ω + (∫ s, b s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω := hindω t
    dsimp only at hMt_le ⊢; rw [hXt_eq]
    linarith [abs_add_le (X₀ ω + ∫ s, b s ω ∂(timeMeasure t)) (hW.itoIntegral σ t ω),
      abs_add_le (X₀ ω) (∫ s, b s ω ∂(timeMeasure t))]
  have hSX_lp : MemLp S_X 2 P :=
    ((((by simpa [Real.norm_eq_abs] using h.memLp_init.norm : MemLp (|X₀ ·|) 2 P).add hB.1).add
      hSM_lp)).mono hSX_ae_meas (hpoint.mono fun ω ⟨hnn, hle⟩ ↦ by
        change ‖S_X ω‖ ≤ ‖|X₀ ω| + B ω + S_M ω‖
        rwa [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (hnn.trans hle)])
  have hsq_ae : ∀ᵐ ω ∂P, S_X ω ^ 2 ≤ 3 * X₀ ω ^ 2 + 3 * B ω ^ 2 + 3 * S_M ω ^ 2 :=
    hpoint.mono fun ω ⟨hnn, hle⟩ ↦ by
      have := pow_le_pow_left₀ hnn hle 2
      have : 0 ≤ (|X₀ ω| - B ω) ^ 2 + (B ω - S_M ω) ^ 2 + (S_M ω - |X₀ ω|) ^ 2 := by positivity
      nlinarith [sq_abs (X₀ ω)]
  have h1i : Integrable (fun ω ↦ 3 * X₀ ω ^ 2) P := h.memLp_init.integrable_sq.const_mul 3
  have h2i : Integrable (fun ω ↦ 3 * B ω ^ 2) P := hB.1.integrable_sq.const_mul 3
  have h3i : Integrable (fun ω ↦ 3 * S_M ω ^ 2) P := hSM_lp.integrable_sq.const_mul 3
  refine ⟨hSX_lp, (integral_mono_ae hSX_lp.integrable_sq ((h1i.add h2i).add h3i) hsq_ae).trans ?_⟩
  rw [integral_add' (h1i.add h2i) h3i, integral_add' h1i h2i,
    integral_const_mul, integral_const_mul, integral_const_mul]; linarith

/-- Running maximum `sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)` of an `L²` Brownian Itô process
belongs to `L²(P)`. -/
theorem memLp_sSup_abs_Icc (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) 2 P :=
  (h.memLp_and_integral_sq_sSup_abs_Icc_le hc T).1

/-- **Doob `L²` maximal bound for an `L²` Brownian Itô process** on `[0, T]`. -/
theorem integral_sq_sSup_abs_Icc_le (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      3 * ∫ ω, X₀ ω ^ 2 ∂P + 3 * (T : ℝ) * ∫ p, b p.1 p.2 ^ 2 ∂((timeMeasure T).prod P) +
        12 * ∫ p, σ p.1 p.2 ^ 2 ∂((timeMeasure T).prod P) :=
  (h.memLp_and_integral_sq_sSup_abs_Icc_le hc T).2

private lemma memLp_uncurry_timeMeasure (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (t : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Xpred, hXpred, hind⟩ :=
    h.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (h.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  refine ((h.memLp_sSup_abs_Icc hc t).comp_snd (timeMeasure t)).mono
    ((hXpred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr (ae_prod_of_indist hind t)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le t),
    Measure.quasiMeasurePreserving_snd.ae h.ae_continuous] with ⟨u, ω⟩ hut hcω
  have hle : |X u ω| ≤ sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩
  change ‖X u ω‖ ≤ ‖sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t)‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma integral_init_mul_itoIntegral_eq_zero (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P)
    {η : ℝ≥0 → Ω → ℝ} (hη : BrownianIntegrable ℱ P η) (t : ℝ≥0) :
    ∫ ω, ξ ω * hW.itoIntegral η t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM := hW.martingale_itoIntegral hc hη
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ 0) hξ
    (hξ₂.integrable_mul (hW.memLp_itoIntegral hc hη t)) (hM.integrable t)
  exact ((integral_condExp (ℱ.le 0)).symm.trans (integral_congr_ae (by
    filter_upwards [hpull, (hM.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ t)).trans
      (hW.itoIntegral_zero_ae_eq hc hη)] with ω hp hz
    change P[ξ * hW.itoIntegral η t | ℱ 0] ω = 0
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]))).trans (integral_zero _ _)

private lemma memLp_uncurry_itoIntegral (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {η : ℝ≥0 → Ω → ℝ} (hη : BrownianIntegrable ℱ P η) (t : ℝ≥0) :
    MemLp (Function.uncurry (hW.itoIntegral η)) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (IsBrownianItoProcess.memLp_uncurry_timeMeasure (hW := hW) (X₀ := 0) (b := 0) hc
    ⟨stronglyMeasurable_zero, MemLp.zero,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩, hη,
      (hW.isStronglyPredictable_itoIntegral hc hη).stronglyAdapted,
      hW.ae_continuous_itoIntegral hc hη, fun _ ↦ .of_forall fun _ ↦ by simp⟩ t)

private lemma memLp_uncurry_drift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {β : ℝ≥0 → Ω → ℝ} (hβ : BrownianIntegrable ℱ P β) (t : ℝ≥0) :
    MemLp (Function.uncurry fun u ω ↦ ∫ s, β s ω ∂(timeMeasure u)) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ((hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_zero MemLp.zero hβ
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩))
      |>.memLp_uncurry_timeMeasure hc t).ae_eq
    (ae_prod_of_indist (hW.itoIntegral_zero_indist hc).symm t |>.mono fun ⟨u, ω⟩ hI0 ↦ ?_)
  have hI0' : 0 = hW.itoIntegral 0 u ω := hI0
  change (0 : Ω → ℝ) ω + (∫ s, β s ω ∂(timeMeasure u)) + hW.itoIntegral 0 u ω = _
  rw [← hI0']; simp

private lemma integral_itoIntegral_mul_drift_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {η β : ℝ≥0 → Ω → ℝ} (hη : BrownianIntegrable ℱ P η) (hβ : BrownianIntegrable ℱ P β)
    (t : ℝ≥0) :
    ∫ ω, hW.itoIntegral η t ω * (∫ s, β s ω ∂(timeMeasure t)) ∂P =
      ∫ p, hW.itoIntegral η p.1 p.2 * β p.1 p.2 ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M := hW.itoIntegral η; have hM := hW.martingale_itoIntegral hc hη
  have hβ_prod := hβ.memLp_timeMeasure t
  have hprod1 : Integrable (fun p : ℝ≥0 × Ω ↦ M t p.2 * β p.1 p.2) ((timeMeasure t).prod P) :=
    ((hW.memLp_itoIntegral hc hη t).comp_snd (timeMeasure t)).integrable_mul hβ_prod
  have hprod2 : Integrable (fun p : ℝ≥0 × Ω ↦ M p.1 p.2 * β p.1 p.2) ((timeMeasure t).prod P) :=
    (memLp_uncurry_itoIntegral (hW := hW) hc hη t).integrable_mul hβ_prod
  rw [integral_congr_ae (.of_forall fun ω ↦ (integral_const_mul (M t ω) (fun s ↦ β s ω)).symm),
    ← integral_prod_symm _ hprod1, integral_prod _ hprod1, integral_prod _ hprod2]
  have hlp : ∀ᵐ s ∂(timeMeasure t), MemLp (β s) 2 P := by
    simpa only [Function.uncurry_apply_pair] using hβ_prod.ae_memLp_prod_right
  refine integral_congr_ae (((ae_timeMeasure_le t).and hlp).mono fun s ⟨hst, hβs_lp⟩ ↦ ?_)
  have hpull := condExp_mul_of_stronglyMeasurable_right (m := ℱ s)
    (hβ.isStronglyPredictable.stronglyAdapted s)
    ((hW.memLp_itoIntegral hc hη t).integrable_mul hβs_lp) (hM.integrable t)
  dsimp only; exact (integral_condExp (ℱ.le s)).symm.trans (integral_congr_ae (by
    filter_upwards [hpull, hM.condExp_ae_eq hst] with ω hp hce
    change P[M t * β s | ℱ s] ω = M s ω * β s ω; rw [hp, Pi.mul_apply, hce]))

/-- **Full `L²` Itô product rule in expectation**: for two `L²` Brownian Itô processes `X` and `Y`
on `(ℱ, W, P)` and every `t : ℝ≥0`,
`E[X_t Y_t] = E[X₀ Y₀] + ∫_{(0, t] × Ω} (X_s b₂(s) + b₁(s) Y_s + σ₁(s) σ₂(s)) d(ds × dP)`. -/
theorem integral_mul_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsBrownianItoProcess hW X₀ b₁ σ₁ X) (h₂ : IsBrownianItoProcess hW Y₀ b₂ σ₂ Y)
    (t : ℝ≥0) :
    ∫ ω, X t ω * Y t ω ∂P = ∫ ω, X₀ ω * Y₀ ω ∂P +
      ∫ p, (X p.1 p.2 * b₂ p.1 p.2 + b₁ p.1 p.2 * Y p.1 p.2 + σ₁ p.1 p.2 * σ₂ p.1 p.2)
        ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A₁ : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∫ s, b₁ s ω ∂(timeMeasure u)
  let A₂ : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∫ s, b₂ s ω ∂(timeMeasure u)
  let M₁ := hW.itoIntegral σ₁; let M₂ := hW.itoIntegral σ₂; let μP := (timeMeasure t).prod P
  have hb₁ := h₁.brownianIntegrable_drift; have hb₂ := h₂.brownianIntegrable_drift
  have hσ₁ := h₁.brownianIntegrable_diffusion; have hσ₂ := h₂.brownianIntegrable_diffusion
  have hX0_lp := h₁.memLp_init; have hY0_lp := h₂.memLp_init
  have hA1_lp := (memLp_integral_timeMeasure hb₁ t).1
  have hA2_lp := (memLp_integral_timeMeasure hb₂ t).1
  have hM1_lp := hW.memLp_itoIntegral hc hσ₁ t; have hM2_lp := hW.memLp_itoIntegral hc hσ₂ t
  have p_X0_b2 : Integrable (fun p : ℝ≥0 × Ω ↦ X₀ p.2 * b₂ p.1 p.2) μP :=
    (hX0_lp.comp_snd (timeMeasure t)).integrable_mul (hb₂.memLp_timeMeasure t)
  have p_b1_Y0 : Integrable (fun p : ℝ≥0 × Ω ↦ b₁ p.1 p.2 * Y₀ p.2) μP :=
    (hb₁.memLp_timeMeasure t).integrable_mul (hY0_lp.comp_snd (timeMeasure t))
  have p_A1_b2 : Integrable (fun p : ℝ≥0 × Ω ↦ A₁ p.1 p.2 * b₂ p.1 p.2) μP :=
    (memLp_uncurry_drift hW hc hb₁ t).integrable_mul (hb₂.memLp_timeMeasure t)
  have p_b1_A2 : Integrable (fun p : ℝ≥0 × Ω ↦ b₁ p.1 p.2 * A₂ p.1 p.2) μP :=
    (hb₁.memLp_timeMeasure t).integrable_mul (memLp_uncurry_drift hW hc hb₂ t)
  have p_M1_b2 : Integrable (fun p : ℝ≥0 × Ω ↦ M₁ p.1 p.2 * b₂ p.1 p.2) μP :=
    (memLp_uncurry_itoIntegral (hW := hW) hc hσ₁ t).integrable_mul (hb₂.memLp_timeMeasure t)
  have p_b1_M2 : Integrable (fun p : ℝ≥0 × Ω ↦ b₁ p.1 p.2 * M₂ p.1 p.2) μP :=
    (hb₁.memLp_timeMeasure t).integrable_mul (memLp_uncurry_itoIntegral (hW := hW) hc hσ₂ t)
  have p_σ1_σ2 : Integrable (fun p : ℝ≥0 × Ω ↦ σ₁ p.1 p.2 * σ₂ p.1 p.2) μP :=
    (hσ₁.memLp_timeMeasure t).integrable_mul (hσ₂.memLp_timeMeasure t)
  have h_M1_Y0 : ∫ ω, M₁ t ω * Y₀ ω ∂P = 0 := by
    simp_rw [mul_comm (M₁ t _) (Y₀ _)]
    exact integral_init_mul_itoIntegral_eq_zero hc h₂.stronglyMeasurable_init hY0_lp hσ₁ t
  have h_X0_A2 : ∫ ω, X₀ ω * A₂ t ω ∂P = ∫ p, X₀ p.2 * b₂ p.1 p.2 ∂μP :=
    (integral_congr_ae (.of_forall fun ω ↦ (integral_const_mul _ _).symm)).trans
      (integral_prod_symm _ p_X0_b2).symm
  have h_A1_Y0 : ∫ ω, A₁ t ω * Y₀ ω ∂P = ∫ p, b₁ p.1 p.2 * Y₀ p.2 ∂μP :=
    (integral_congr_ae (.of_forall fun ω ↦ (integral_mul_const _ _).symm)).trans
      (integral_prod_symm _ p_b1_Y0).symm
  have h_A1_M2 : ∫ ω, A₁ t ω * M₂ t ω ∂P = ∫ p, b₁ p.1 p.2 * M₂ p.1 p.2 ∂μP := by
    simp_rw [mul_comm (A₁ t _) (M₂ t _), mul_comm (b₁ _ _) (M₂ _ _)]
    exact integral_itoIntegral_mul_drift_eq hc hσ₂ hb₁ t
  have h_A1_A2 : ∫ ω, A₁ t ω * A₂ t ω ∂P =
      (∫ p, A₁ p.1 p.2 * b₂ p.1 p.2 ∂μP) + ∫ p, b₁ p.1 p.2 * A₂ p.1 p.2 ∂μP := by
    have hs : Integrable (fun p : ℝ≥0 × Ω ↦ A₁ p.1 p.2 * b₂ p.1 p.2 + b₁ p.1 p.2 * A₂ p.1 p.2) μP :=
      p_A1_b2.add p_b1_A2
    rw [← integral_add p_A1_b2 p_b1_A2, integral_prod_symm _ hs]
    refine integral_congr_ae ?_
    filter_upwards [hb₁.locallyBrownianIntegrable.ae_integrableOn,
      hb₂.locallyBrownianIntegrable.ae_integrableOn] with ω hb1ω hb2ω
    exact integral_prod_integral_timeMeasure_eq
      (by rw [timeMeasure_eq_restrict_nnvolume]; exact hb1ω t)
      (by rw [timeMeasure_eq_restrict_nnvolume]; exact hb2ω t)
  let Ysum : Ω → ℝ := fun ω ↦ Y₀ ω + A₂ t ω + M₂ t ω
  have hYsum_lp : MemLp Ysum 2 P := (hY0_lp.add hA2_lp).add hM2_lp
  have hl1 := hX0_lp.integrable_mul hYsum_lp; have hl2 := hA1_lp.integrable_mul hYsum_lp
  have hl3 := hM1_lp.integrable_mul hYsum_lp
  have hexp3 {U : Ω → ℝ} (hU : MemLp U 2 P) : ∫ ω, (U * Ysum) ω ∂P =
      (∫ ω, U ω * Y₀ ω ∂P) + (∫ ω, U ω * A₂ t ω ∂P) + ∫ ω, U ω * M₂ t ω ∂P := by
    have j1 := hU.integrable_mul hY0_lp; have j2 := hU.integrable_mul hA2_lp
    have j3 := hU.integrable_mul hM2_lp
    rw [show U * Ysum = (U * Y₀ + U * A₂ t) + U * M₂ t by ext; dsimp [Ysum]; ring,
      integral_add' (j1.add j2) j3, integral_add' j1 j2]; rfl
  have hae : (fun ω ↦ X t ω * Y t ω) =ᵐ[P] (X₀ * Ysum + A₁ t * Ysum) + M₁ t * Ysum := by
    filter_upwards [h₁.ae_eq_decomp t, h₂.ae_eq_decomp t] with ω hXω hYω
    simp only [Pi.add_apply, Pi.mul_apply, A₁, A₂, M₁, M₂, Ysum]; rw [hXω, hYω]; ring
  have p1 := (p_X0_b2.add p_A1_b2).add p_M1_b2; have p2 := (p_b1_Y0.add p_b1_A2).add p_b1_M2
  have hrhs_ae : (fun p : ℝ≥0 × Ω ↦
      X p.1 p.2 * b₂ p.1 p.2 + b₁ p.1 p.2 * Y p.1 p.2 + σ₁ p.1 p.2 * σ₂ p.1 p.2) =ᵐ[μP]
      ((((fun p ↦ X₀ p.2 * b₂ p.1 p.2) + fun p ↦ A₁ p.1 p.2 * b₂ p.1 p.2) +
          fun p ↦ M₁ p.1 p.2 * b₂ p.1 p.2) +
        (((fun p ↦ b₁ p.1 p.2 * Y₀ p.2) + fun p ↦ b₁ p.1 p.2 * A₂ p.1 p.2) +
          fun p ↦ b₁ p.1 p.2 * M₂ p.1 p.2)) + fun p ↦ σ₁ p.1 p.2 * σ₂ p.1 p.2 := by
    filter_upwards [ae_prod_of_indist (h₁.indist_itoProcess hc) t,
      ae_prod_of_indist (h₂.indist_itoProcess hc) t] with ⟨u, ω⟩ hXu hYu
    have hXu' : X u ω = X₀ ω + A₁ u ω + M₁ u ω := hXu
    have hYu' : Y u ω = Y₀ ω + A₂ u ω + M₂ u ω := hYu
    simp only [Pi.add_apply]; rw [hXu', hYu']; ring
  rw [integral_congr_ae hae, integral_add' (hl1.add hl2) hl3, integral_add' hl1 hl2,
    hexp3 hX0_lp, hexp3 hA1_lp, hexp3 hM1_lp, integral_congr_ae hrhs_ae,
    integral_add' (p1.add p2) p_σ1_σ2, integral_add' p1 p2,
    integral_add' (p_X0_b2.add p_A1_b2) p_M1_b2, integral_add' p_X0_b2 p_A1_b2,
    integral_add' (p_b1_Y0.add p_b1_A2) p_b1_M2, integral_add' p_b1_Y0 p_b1_A2,
    integral_init_mul_itoIntegral_eq_zero hc h₁.stronglyMeasurable_init hX0_lp hσ₂ t, h_M1_Y0,
    hW.integral_mul_itoIntegral hc hσ₁ hσ₂ t, h_X0_A2, h_A1_Y0,
    integral_itoIntegral_mul_drift_eq hc hσ₁ hb₂ t, h_A1_M2, h_A1_A2]
  dsimp only [μP]; ring

/-- **Deterministic `C¹`-weighted `L²` Itô product rule in expectation**: if `f : ℝ → ℝ` has
continuous derivative `f'` on `[0, t]`, then `f(t) E[X_t Y_t] - f(0) E[X₀ Y₀]` equals the Lebesgue
integral over `(0, t]` of `f'(s) E[X_s Y_s] + f(s) E[X_s b₂(s) + b₁(s) Y_s + σ₁(s) σ₂(s)]`. -/
theorem integral_mul_det_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsBrownianItoProcess hW X₀ b₁ σ₁ X) (h₂ : IsBrownianItoProcess hW Y₀ b₂ σ₂ Y)
    {f f' : ℝ → ℝ} (t : ℝ≥0)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt f (f' s) (Set.Icc (0 : ℝ) t) s)
    (hf' : ContinuousOn f' (Set.Icc (0 : ℝ) t)) :
    f t * ∫ ω, X t ω * Y t ω ∂P - f 0 * ∫ ω, X₀ ω * Y₀ ω ∂P =
      ∫ s in Set.Ioc (0 : ℝ) t,
        (f' s * ∫ ω, X s.toNNReal ω * Y s.toNNReal ω ∂P +
          f s * ∫ ω, (X s.toNNReal ω * b₂ s.toNNReal ω + b₁ s.toNNReal ω * Y s.toNNReal ω +
            σ₁ s.toNNReal ω * σ₂ s.toNNReal ω) ∂P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ψ : ℝ≥0 → ℝ := fun u ↦ ∫ ω, (X u ω * b₂ u ω + b₁ u ω * Y u ω + σ₁ u ω * σ₂ u ω) ∂P
  let h_real : ℝ → ℝ := fun s ↦ ψ s.toNNReal; let g₀ : ℝ := ∫ ω, X₀ ω * Y₀ ω ∂P
  have hprod_int (u : ℝ≥0) : Integrable (fun p : ℝ≥0 × Ω ↦
      X p.1 p.2 * b₂ p.1 p.2 + b₁ p.1 p.2 * Y p.1 p.2 + σ₁ p.1 p.2 * σ₂ p.1 p.2)
      ((timeMeasure u).prod P) :=
    (((h₁.memLp_uncurry_timeMeasure hc u).integrable_mul
      (h₂.brownianIntegrable_drift.memLp_timeMeasure u)).add
      ((h₁.brownianIntegrable_drift.memLp_timeMeasure u).integrable_mul
        (h₂.memLp_uncurry_timeMeasure hc u))).add
      ((h₁.brownianIntegrable_diffusion.memLp_timeMeasure u).integrable_mul
        (h₂.brownianIntegrable_diffusion.memLp_timeMeasure u))
  have hh_ioc : IntegrableOn h_real (Set.Ioc 0 (t : ℝ)) volume := by
    have hψ_int : Integrable ψ (timeMeasure t) := (hprod_int t).integral_prod_left
    rwa [show ψ = h_real ∘ ((↑) : ℝ≥0 → ℝ) by ext u; simp [h_real, Real.toNNReal_coe],
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
      map_coe_timeMeasure] at hψ_int
  have hg_eq (s : ℝ) (hs : 0 ≤ s) :
      ∫ ω, X s.toNNReal ω * Y s.toNNReal ω ∂P = g₀ + ∫ u in Set.Ioc 0 s, h_real u := by
    rw [h₁.integral_mul_eq hc h₂ s.toNNReal, integral_prod _ (hprod_int s.toNNReal),
      integral_timeMeasure_eq_setIntegral, Real.coe_toNNReal s hs]
  have hibp := integral_det_ibp_Ioc (g₀ := g₀) t.coe_nonneg hf hf' hh_ioc
  rw [show g₀ + ∫ u in Set.Ioc (0 : ℝ) t, h_real u = ∫ ω, X t ω * Y t ω ∂P by
    simpa only [Real.toNNReal_coe] using (hg_eq t t.coe_nonneg).symm] at hibp
  exact hibp.trans (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [← hg_eq s hs.1.le])

end ProbabilityTheory.IsBrownianItoProcess

namespace MeasureTheory

/-- **Conditional `L²` contraction (Pythagorean inequality)**: for `Z ∈ L²(P)` and `m ≤ mΩ`,
`∫ ω, (Z ω - P[Z | m] ω) ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P`. -/
theorem integral_sq_sub_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, (Z ω - P[Z | m] ω) ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P := by
  let Y : Ω → ℝ := P[Z | m]
  have hY_lp : MemLp Y 2 P := hZ.condExp (m := m) one_le_two
  have hYZ_int := hY_lp.integrable_mul hZ
  have hcross : ∫ ω, Y ω * Z ω ∂P = ∫ ω, Y ω ^ 2 ∂P :=
    ((integral_condExp hm).symm.trans (integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hYZ_int
        (hZ.integrable one_le_two)))).trans (by dsimp [Y]; simp_rw [sq])
  have h1 := hZ.integrable_sq; have h2 := hYZ_int.const_mul 2
  have hexp : ∫ ω, (Z ω - Y ω) ^ 2 ∂P = ∫ ω, Z ω ^ 2 ∂P - ∫ ω, Y ω ^ 2 ∂P := by
    rw [show (fun ω ↦ (Z ω - Y ω) ^ 2) = fun ω ↦ (Z ω ^ 2 - 2 * (Y ω * Z ω)) + Y ω ^ 2 by
        ext ω; ring,
      integral_add (f := fun ω ↦ Z ω ^ 2 - 2 * (Y ω * Z ω)) (g := fun ω ↦ Y ω ^ 2)
        (h1.sub h2) hY_lp.integrable_sq,
      integral_sub (f := fun ω ↦ Z ω ^ 2) (g := fun ω ↦ 2 * (Y ω * Z ω)) h1 h2,
      integral_const_mul, hcross]; ring
  have hnn : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  change ∫ ω, (Z ω - Y ω) ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P; linarith

end MeasureTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section IncrementOrthogonality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma integral_weighted_brownian_sub_mul_itoIntegral_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {s t : ℝ≥0} (hst : s ≤ t) {θ : Ω → ℝ} (hθ : StronglyMeasurable[ℱ s] θ)
    (hθ₂ : MemLp θ 2 P) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∫ ω, (θ ω * (W t ω - W s ω)) * (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ∂P =
      ∫ p, (Set.Ioc s t).indicator (fun u ↦ θ p.2 * H u p.2) p.1 ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then s else t
  have hτ : MonotoneOn τ (Set.Iic 1) := fun i _ j _ hij ↦ by
    dsimp [τ]; split_ifs with h1 h2 h2 <;> [exact le_rfl; exact hst; omega; exact le_rfl]
  have ha : ∀ j < 1, StronglyMeasurable[ℱ (τ j)] θ := fun j hj ↦ by
    obtain rfl := Nat.lt_one_iff.mp hj; simpa [τ] using hθ
  have ha₂ : ∀ j < 1, MemLp θ 2 P := fun _ _ ↦ hθ₂
  let K : ℝ≥0 → Ω → ℝ := simpleHolding τ 1 (fun _ ↦ θ)
  let H_tr : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ s then H u ω else 0
  have hIK_ae : hW.itoIntegral K t =ᵐ[P] fun ω ↦ θ ω * (W t ω - W s ω) :=
    ((hW.itoIntegral_simpleHolding_indist hc hτ ha ha₂).ae_eq_eval t).mono fun _ hsh ↦
      hsh.trans (by simp [simpleGains_def, τ, min_eq_left hst])
  have hIH_ae : hW.itoIntegral (H - H_tr) t =ᵐ[P]
      fun ω ↦ hW.itoIntegral H t ω - hW.itoIntegral H s ω := by
    filter_upwards [(hW.itoIntegral_sub_indist hc hH (hH.ite_le_const s)).ae_eq_eval t,
      (hW.itoIntegral_indicator_Iic_indist hc hH s).ae_eq_eval t] with ω hsub hstop
    have hsub' : hW.itoIntegral (H - H_tr) t ω =
        hW.itoIntegral H t ω - hW.itoIntegral H_tr t ω := hsub
    have hstop' : hW.itoIntegral H_tr t ω = hW.itoIntegral H (min t s) ω := hstop
    rw [min_eq_right hst] at hstop'; exact hsub'.trans (congrArg (hW.itoIntegral H t ω - ·) hstop')
  rw [integral_congr_ae (by filter_upwards [hIK_ae, hIH_ae] with ω h1 h2; rw [← h1, ← h2]),
    hW.integral_mul_itoIntegral hc (brownianIntegrable_simpleHolding ha ha₂)
      (hH.sub (hH.ite_le_const s)) t]
  refine congrArg (fun f : ℝ≥0 × Ω → ℝ ↦ ∫ p, f p ∂((timeMeasure t).prod P))
    (funext fun ⟨u, ω⟩ ↦ ?_)
  change K u ω * (H u ω - H_tr u ω) = (Set.Ioc s t).indicator (fun r ↦ θ ω * H r ω) u
  by_cases hu : u ∈ Set.Ioc s t
  · rw [show K u ω = θ ω from simpleHolding_of_mem_Ioc hτ Nat.zero_lt_one (by simpa [τ] using hu) ω]
    simp [H_tr, not_le.mpr hu.1, hu]
  · rw [show K u ω = 0 by simp [K, simpleHolding_def,
      Set.indicator_of_notMem (by simpa [τ] using hu : u ∉ Set.Ioc (τ 0) (τ 1))]]
    simp [hu]

/-- **Brownian increment covariance with an Itô integral increment (`θ = 1`)**: for `s ≤ t` and
`H ∈ BrownianIntegrable ℱ P`,
`E[(W_t - W_s)(I_H(t) - I_H(s))] = ∫_{(0, t] × Ω} H - ∫_{(0, s] × Ω} H`. -/
theorem integral_brownian_sub_mul_itoIntegral_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (W t ω - W s ω) * (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ∂P =
       ∫ p, H p.1 p.2 ∂((timeMeasure t).prod P) - ∫ p, H p.1 p.2 ∂((timeMeasure s).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 := hW.integral_weighted_brownian_sub_mul_itoIntegral_sub hc hst
    (stronglyMeasurable_const (b := (1 : ℝ))) (memLp_const 1) hH
  simp only [one_mul] at h1; rw [h1]
  let H_tr : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ s then H u ω else 0
  have hHt_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable one_le_two
  have hHs_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) ((timeMeasure s).prod P) :=
    (hH.memLp_timeMeasure s).integrable one_le_two
  have hHtr_int : Integrable (fun p : ℝ≥0 × Ω ↦ H_tr p.1 p.2) ((timeMeasure t).prod P) :=
    ((hH.ite_le_const s).memLp_timeMeasure t).integrable one_le_two
  have hdiff : (fun p : ℝ≥0 × Ω ↦ (Set.Ioc s t).indicator (fun u ↦ H u p.2) p.1) =ᵐ[
      (timeMeasure t).prod P] fun p ↦ H p.1 p.2 - H_tr p.1 p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le t)).mono fun ⟨u, ω⟩ hut ↦ by
      by_cases hus : u ≤ s <;> simp [H_tr, Set.mem_Ioc, hus, hut, not_lt.mpr]
  rw [integral_congr_ae hdiff, integral_sub hHt_int hHtr_int,
    integral_prod _ hHtr_int, integral_prod _ hHs_int,
    show (fun u ↦ ∫ ω, H_tr u ω ∂P) = (Set.Iic s).indicator (fun u ↦ ∫ ω, H u ω ∂P) by
      ext u; by_cases hus : u ≤ s <;> simp [H_tr, hus],
    integral_indicator measurableSet_Iic, timeMeasure_restrict_Iic hst]

/-- **Weighted Brownian increment covariance with a deterministic Itô integral increment**: for
`s ≤ t`, `θ : Ω → ℝ` strongly `ℱ s`-measurable in `L²(P)`, and `H u ω = h u`,
`E[(θ (W_t - W_s)) (I_H(t) - I_H(s))] = E[θ] * ∫ u in Set.Ioc s t, h u ∂(timeMeasure t)`. -/
theorem integral_mul_brownian_sub_mul_itoIntegral_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {θ : Ω → ℝ} (hθ : StronglyMeasurable[ℱ s] θ) (hθ₂ : MemLp θ 2 P)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {h : ℝ≥0 → ℝ} (hdet : ∀ u ω, H u ω = h u) :
    ∫ ω, (θ ω * (W t ω - W s ω)) * (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ∂P =
      (∫ ω, θ ω ∂P) * ∫ u in Set.Ioc s t, h u ∂(timeMeasure t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [hW.integral_weighted_brownian_sub_mul_itoIntegral_sub hc hst hθ hθ₂ hH,
    show (fun p : ℝ≥0 × Ω ↦ (Set.Ioc s t).indicator (fun u ↦ θ p.2 * H u p.2) p.1) =
        fun p ↦ ((Set.Ioc s t).indicator h p.1) * θ p.2 by
      ext ⟨u, ω⟩; by_cases hu : u ∈ Set.Ioc s t <;> simp [hu, hdet u ω, mul_comm],
    integral_prod_mul (f := (Set.Ioc s t).indicator h) (g := θ), mul_comm,
    integral_indicator measurableSet_Ioc]

end IncrementOrthogonality
end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

private lemma exists_wiener_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm,
    continuous_gluedWienerProcess⟩

/-- **Positive `[Nontrivial]` witness**: on a nontrivial Wiener probability space,
`X = hW.itoProcess 0 1 1` satisfies `IsBrownianItoProcess hW 0 1 1 X` with `E[(X 1)²] = 2`. -/
theorem exists_nontrivial_isBrownianItoProcess :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P) (X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      IsBrownianItoProcess hW 0 1 1 X ∧ ∫ ω, (X 1 ω) ^ 2 ∂P = 2 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW⟩ := exists_wiener_model
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  have h1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  let X := hW.itoProcess 0 1 1
  have hX := hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_zero MemLp.zero h1 h1
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, X, hnt, hcW, hX, ?_⟩
  have hEX (u : ℝ≥0) : ∫ ω, X u ω ∂P = (u : ℝ) := by
    rw [hX.integral_eq hc u, show (fun p : ℝ≥0 × Ω ↦ (1 : ℝ≥0 → Ω → ℝ) p.1 p.2) =
      fun _ ↦ (1 : ℝ) * (1 : ℝ) from funext fun _ ↦ (mul_one 1).symm,
      integral_prod_mul (f := fun _ : ℝ≥0 ↦ (1 : ℝ)) (g := fun _ : Ω ↦ (1 : ℝ))]
    simp [Measure.real]
  have hx : Integrable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2) ((timeMeasure 1).prod P) :=
    (hX.memLp_uncurry_timeMeasure hc 1).integrable one_le_two
  have hsec (u : ℝ≥0) : ∫ ω, (X u ω + X u ω + (1 : ℝ)) ∂P = 2 * (u : ℝ) + 1 := by
    rw [show (fun ω ↦ X u ω + X u ω + (1 : ℝ)) = fun ω ↦ 2 * X u ω + 1 by ext ω; ring,
      integral_add (((hX.memLp hc u).integrable one_le_two).const_mul 2) (integrable_const 1),
      integral_const_mul, hEX u, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hmul : ∫ ω, (X 1 ω) ^ 2 ∂P =
      ∫ p : ℝ≥0 × Ω, (X p.1 p.2 + X p.1 p.2 + (1 : ℝ)) ∂((timeMeasure 1).prod P) := by
    simpa only [sq, Pi.zero_apply, Pi.one_apply, mul_zero, integral_zero, zero_add, mul_one,
      one_mul] using hX.integral_mul_eq hc hX 1
  rw [hmul, integral_prod (fun p ↦ X p.1 p.2 + X p.1 p.2 + 1)
    ((hx.add hx).add (integrable_const 1))]
  simp_rw [hsec]
  rw [integral_timeMeasure_eq_setIntegral 1 (fun u : ℝ≥0 ↦ 2 * (u : ℝ) + 1), NNReal.coe_one,
    setIntegral_congr_fun measurableSet_Ioc (g := fun s : ℝ ↦ 2 * s + 1) (fun s hs ↦ by
      change 2 * (s.toNNReal : ℝ) + 1 = 2 * s + 1; rw [Real.coe_toNNReal s hs.1.le]),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (f := fun s : ℝ ↦ 2 * s) (g := fun _ : ℝ ↦ (1 : ℝ))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- **Negative `[Nontrivial]` witness**: on a nontrivial Wiener probability space, the jump process
`X t _ = if t = 0 then 0 else 1` fails `IsBrownianItoProcess hW 0 0 0 X`. -/
theorem exists_nontrivial_not_isBrownianItoProcess :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P) (X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      StronglyAdapted ℱ X ∧ ¬ IsBrownianItoProcess hW 0 0 0 X := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW⟩ := exists_wiener_model
  let X : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t = 0 then 0 else 1
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ by
    by_cases ht : t = 0
    · rw [show X t = 0 by ext _; simp [X, ht]]; exact stronglyMeasurable_zero
    · rw [show X t = fun _ ↦ (1 : ℝ) by ext _; simp [X, ht]]; exact stronglyMeasurable_const
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, X, hnt, hcW, hX_sa, fun hito ↦ ?_⟩
  obtain ⟨ω, hcont⟩ := hito.ae_continuous.exists
  have hlim : Tendsto (fun n : ℕ ↦ X (1 / ((n : ℝ≥0) + 1)) ω) atTop (𝓝 (X 0 ω)) :=
    (hcont.tendsto 0).comp
      (NNReal.tendsto_coe.mp (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [show (fun n : ℕ ↦ X (1 / ((n : ℝ≥0) + 1)) ω) = fun _ ↦ (1 : ℝ) from
      funext fun n ↦ ite_eq_right_iff.mpr fun h0 ↦
        absurd h0 (by positivity : (1 / ((n : ℝ≥0) + 1) : ℝ≥0) ≠ 0),
    show X 0 ω = 0 by simp [X]] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end ProbabilityTheory

end
end
