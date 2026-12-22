module

public import PaperLib.Probability.MarkovChain.KernelConvergence
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Topological Irreducibility, Accessibility, the $e$-Property, and Ergodic Uniqueness–Existence

Topological accessibility, the $e$-property, Kapica–Ślęczka–Tułecki invariant-measure uniqueness,
and continuous-time Krylov–Bogoliubov existence for Markov semigroups on metric Borel spaces.

## Main declarations

* `ProbabilityTheory.IsTopologicallyIrreducible`, `ProbabilityTheory.resolventENNProb`,
  `ProbabilityTheory.resolventProb`, `ProbabilityTheory.resolventMeasure`,
  `ProbabilityTheory.resolventKernel`, `ProbabilityTheory.IsAccessibleTo`,
  `ProbabilityTheory.isAccessibleTo_of_forall_nhds_exists_Icc_pos`,
  `ProbabilityTheory.IsTopologicallyIrreducible.isAccessibleTo`.
* `ProbabilityTheory.HasEProperty`, `ProbabilityTheory.hasEProperty_of_forall_lipschitz_le`,
  `ProbabilityTheory.hasEProperty_of_coupled_sq_le`.
* `ProbabilityTheory.eq_of_hasEProperty_of_isAccessibleTo`,
  `ProbabilityTheory.IsFellerSemigroup`, `ProbabilityTheory.semigroupCesaroMeasure`,
  `ProbabilityTheory.exists_invariant_of_isTightMeasureSet_cesaro`.

## References

* Jian Wang, Hao Yang, Jianliang Zhai, Tusheng Zhang, *Accessibility of SPDEs driven by pure
  jump noise and its applications*, arXiv:2209.04875 (2022) (source licensed under CC BY 4.0).
-/
@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Topological Irreducibility, Exponential Resolvent, and Accessibility -/
section ResolventAndAccessibility

variable {S : Type*}

/-- **Topological irreducibility** of `P : ℝ → Kernel S S`: every nonempty open set is hit with
positive probability at every `t > 0` from every state `x : S`. -/
def IsTopologicallyIrreducible [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → Kernel S S) : Prop :=
  ∀ t > 0, ∀ x : S, ∀ B : Set S, IsOpen B → B.Nonempty → 0 < P t x B

/-- Definitional unfolding of `ProbabilityTheory.IsTopologicallyIrreducible`. -/
theorem isTopologicallyIrreducible_def [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → Kernel S S) : IsTopologicallyIrreducible P =
      (∀ t > 0, ∀ x : S, ∀ B : Set S, IsOpen B → B.Nonempty → 0 < P t x B) := rfl

/-- Characterization of `ProbabilityTheory.IsTopologicallyIrreducible`. -/
@[simp, grind =]
theorem isTopologicallyIrreducible_iff [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} : IsTopologicallyIrreducible P ↔
      ∀ t > 0, ∀ x : S, ∀ B : Set S, IsOpen B → B.Nonempty → 0 < P t x B := Iff.rfl

/-- Positivity of `P t x B` for nonempty open `B` and `t > 0` under topological irreducibility. -/
theorem IsTopologicallyIrreducible.apply_pos [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsTopologicallyIrreducible P) {t : ℝ} (ht : 0 < t)
    (x : S) {B : Set S} (hB : IsOpen B) (hne : B.Nonempty) : 0 < P t x B := hP t ht x B hB hne

/-- Real-valued positivity of `(P t x).real B` under topological irreducibility and finiteness. -/
theorem IsTopologicallyIrreducible.apply_real_pos [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsTopologicallyIrreducible P) {t : ℝ} (ht : 0 < t)
    (x : S) [IsFiniteMeasure (P t x)] {B : Set S} (hB : IsOpen B) (hne : B.Nonempty) :
    0 < (P t x).real B := ENNReal.toReal_pos (hP.apply_pos ht x hB hne).ne' (measure_ne_top _ _)

/-- **Extended-nonnegative exponential resolvent probability**:
`∫⁻ t in Ioi 0, ENNReal.ofReal (lam * Real.exp (-lam * t)) * P t x U`. -/
def resolventENNProb [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) (x : S)
    (U : Set S) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (lam * Real.exp (-lam * t)) * P t x U

/-- Definitional unfolding of `ProbabilityTheory.resolventENNProb`. -/
theorem resolventENNProb_def [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) :
    resolventENNProb P lam =
      fun x U ↦ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (lam * Real.exp (-lam * t)) * P t x U := rfl

/-- Pointwise evaluation of `ProbabilityTheory.resolventENNProb`. -/
@[simp, grind =]
theorem resolventENNProb_apply [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) (x : S)
    (U : Set S) : resolventENNProb P lam x U =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (lam * Real.exp (-lam * t)) * P t x U := rfl

/-- **Real-valued exponential resolvent transition probability**:
`lam * ∫ t in Ioi 0, Real.exp (-lam * t) * (P t x).real U`. -/
def resolventProb [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) (x : S) (U : Set S) : ℝ :=
  lam * ∫ t in Set.Ioi 0, Real.exp (-lam * t) * (P t x).real U

/-- Definitional unfolding of `ProbabilityTheory.resolventProb`. -/
theorem resolventProb_def [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) :
    resolventProb P lam =
      fun x U ↦ lam * ∫ t in Set.Ioi 0, Real.exp (-lam * t) * (P t x).real U := rfl

/-- Pointwise evaluation of `ProbabilityTheory.resolventProb`. -/
@[simp, grind =]
theorem resolventProb_apply [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) (x : S)
    (U : Set S) : resolventProb P lam x U =
      lam * ∫ t in Set.Ioi 0, Real.exp (-lam * t) * (P t x).real U := rfl

/-- **Resolvent measure** at rate `lam` starting from `x`, via `Measure.bind` with
`expMeasure lam`. -/
def resolventMeasure [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) (x : S) : Measure S :=
  (expMeasure lam).bind (fun t ↦ P t x)

/-- Definitional unfolding of `ProbabilityTheory.resolventMeasure`. -/
theorem resolventMeasure_def [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) :
    resolventMeasure P lam = fun x ↦ (expMeasure lam).bind (fun t ↦ P t x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.resolventMeasure`. -/
@[simp, grind =]
theorem resolventMeasure_apply [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ) (x : S) :
    resolventMeasure P lam x = (expMeasure lam).bind (fun t ↦ P t x) := rfl

private lemma ae_pos_expMeasure (lam : ℝ) : ∀ᵐ t ∂(expMeasure lam), 0 < t := by
  have hc : {t : ℝ | ¬ 0 < t} = (Ioi 0)ᶜ := rfl
  rw [ae_iff, hc, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi.compl]
  have heq : gammaPDF 1 lam = fun t ↦ ENNReal.ofReal (exponentialPDFReal lam t) := rfl
  rw [heq, setLIntegral_eq_zero_iff measurableSet_Ioi.compl
    (measurable_exponentialPDFReal lam).ennreal_ofReal]
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff, measure_singleton]] with t ht htc
  exact exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.mp htc) ht)

private lemma expMeasure_eq_restrict_withDensity (lam : ℝ) :
    expMeasure lam = (volume.restrict (Ioi 0)).withDensity (exponentialPDF lam) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) (ae_pos_expMeasure lam),
    expMeasure, gammaMeasure, restrict_withDensity measurableSet_Ioi]; rfl

private lemma expMeasure_ac_restrict (lam : ℝ) : expMeasure lam ≪ volume.restrict (Ioi 0) := by
  rw [expMeasure_eq_restrict_withDensity lam]; exact withDensity_absolutelyContinuous _ _

/-- `resolventMeasure P lam x` is a probability measure for `lam > 0` and Markov `P`. -/
theorem isProbabilityMeasure_resolventMeasure [MeasurableSpace S]
    {P : ℝ → Kernel S S} {lam : ℝ} {x : S} (hlam : 0 < lam) (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hmeas : AEMeasurable (fun t ↦ P t x) (volume.restrict (Set.Ioi 0))) :
    IsProbabilityMeasure (resolventMeasure P lam x) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  refine ⟨?_⟩
  rw [resolventMeasure_apply,
    Measure.bind_apply MeasurableSet.univ (hmeas.mono_ac (expMeasure_ac_restrict lam))]
  have hae : (fun t ↦ P t x univ) =ᵐ[expMeasure lam] fun _ ↦ 1 := by
    filter_upwards [ae_pos_expMeasure lam] with t ht
    have : IsMarkovKernel (P t) := hP t ht; simp
  rw [lintegral_congr_ae hae, lintegral_one, measure_univ]

/-- `resolventMeasure P lam x B` agrees with `resolventENNProb P lam x B` on measurable sets. -/
theorem resolventMeasure_apply_eq_resolventENNProb [MeasurableSpace S]
    {P : ℝ → Kernel S S} {lam : ℝ} {x : S} {B : Set S} (hB : MeasurableSet B)
    (hmeas : AEMeasurable (fun t ↦ P t x) (volume.restrict (Set.Ioi 0))) :
    resolventMeasure P lam x B = resolventENNProb P lam x B := by
  let g : ℝ → Measure S := hmeas.mk (fun t ↦ P t x)
  have hg_ae : (fun t ↦ P t x) =ᵐ[volume.restrict (Set.Ioi 0)] g := hmeas.ae_eq_mk
  have hg_exp : (fun t ↦ P t x) =ᵐ[expMeasure lam] g :=
    hg_ae.filter_mono (expMeasure_ac_restrict lam).ae_le
  have hm_gB : Measurable (fun t ↦ g t B) := (Measure.measurable_coe hB).comp hmeas.measurable_mk
  have hexp_m : Measurable (exponentialPDF lam) :=
    (measurable_exponentialPDFReal lam).ennreal_ofReal
  rw [resolventMeasure_apply, Measure.bind_apply hB (hmeas.mono_ac (expMeasure_ac_restrict lam)),
    lintegral_congr_ae (hg_exp.mono fun t ht ↦ congrArg (fun m : Measure S ↦ m B) ht),
    expMeasure_eq_restrict_withDensity lam, lintegral_withDensity_eq_lintegral_mul _ hexp_m hm_gB,
    resolventENNProb_apply]
  refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hg_ae] with t ht htIoi
  dsimp only [Pi.mul_apply]; rw [exponentialPDF_of_nonneg (le_of_lt htIoi), neg_mul, ht htIoi]

/-- Integrability of `t ↦ exp (-lam * t) * (P t x).real U` on `(0, ∞)`. -/
theorem integrableOn_exp_mul_measureReal [MeasurableSpace S]
    {P : ℝ → Kernel S S} {lam : ℝ} {x : S} {U : Set S} (hlam : 0 < lam)
    (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hsm : AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0))) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (P t x).real U) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t ↦ Real.exp (-lam * t)) (Set.Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hlam
  refine hdom.mono' ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable.mul hsm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have : IsMarkovKernel (P t) := hP t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one

/-- Bridge `ENNReal.ofReal (resolventProb P lam x U) = resolventENNProb P lam x U`. -/
theorem ofReal_resolventProb_eq_resolventENNProb [MeasurableSpace S]
    {P : ℝ → Kernel S S} {lam : ℝ} {x : S} {U : Set S} (hlam : 0 < lam)
    (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hsm : AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0))) :
    ENNReal.ofReal (resolventProb P lam x U) = resolventENNProb P lam x U := by
  rw [resolventProb_apply, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_measureReal hlam hP hsm).const_mul lam)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        mul_nonneg hlam.le (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)),
    resolventENNProb_apply]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have : IsMarkovKernel (P t) := hP t ht
  rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hlam.le (Real.exp_pos _).le), ofReal_measureReal]

/-- Bridge `(resolventMeasure P lam x).real B = resolventProb P lam x B`. -/
theorem resolventMeasure_real_eq_resolventProb [MeasurableSpace S]
    {P : ℝ → Kernel S S} {lam : ℝ} {x : S} {B : Set S} (hlam : 0 < lam)
    (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hmeas : AEMeasurable (fun t ↦ P t x) (volume.restrict (Set.Ioi 0))) (hB : MeasurableSet B) :
    (resolventMeasure P lam x).real B = resolventProb P lam x B := by
  have : IsProbabilityMeasure (resolventMeasure P lam x) :=
    isProbabilityMeasure_resolventMeasure hlam hP hmeas
  have hnn : 0 ≤ resolventProb P lam x B := mul_nonneg hlam.le
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
      measureReal_nonneg)
  rw [Measure.real, resolventMeasure_apply_eq_resolventENNProb hB hmeas,
    ← ofReal_resolventProb_eq_resolventENNProb hlam hP
      (((Measure.measurable_coe hB).comp_aemeasurable hmeas).ennreal_toReal.aestronglyMeasurable),
    ENNReal.toReal_ofReal hnn]

/-- **Resolvent Markov kernel** `resolventKernel P lam hmeas` at rate `lam`. -/
def resolventKernel [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ)
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B)) :
    Kernel S S where
  toFun := resolventMeasure P lam
  measurable' := by
    have : SigmaFinite (expMeasure lam) := by
      rw [expMeasure, gammaMeasure]
      exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hP_un : Measurable (Function.uncurry (fun t x ↦ (P t x : Measure S))) :=
      Measure.measurable_of_measurable_coe _ hmeas
    have hfun : (fun x ↦ resolventMeasure P lam x B) =
        fun x ↦ ∫⁻ t, P t x B ∂(expMeasure lam) := funext fun x ↦
      Measure.bind_apply hB (hP_un.comp (measurable_id.prodMk measurable_const)).aemeasurable
    rw [hfun]; exact (hmeas B hB).lintegral_prod_left'

/-- Definitional unfolding of `ProbabilityTheory.resolventKernel`. -/
theorem resolventKernel_def [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ)
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B)) :
    (resolventKernel P lam hmeas : S → Measure S) = resolventMeasure P lam := rfl

/-- Pointwise evaluation of `ProbabilityTheory.resolventKernel`. -/
@[simp, grind =]
theorem resolventKernel_apply [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ)
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B)) (x : S) :
    resolventKernel P lam hmeas x = (expMeasure lam).bind (fun t ↦ P t x) := rfl

/-- `resolventKernel P lam hmeas` equals `resolventMeasure P lam x` at every state `x`. -/
theorem resolventKernel_eq_resolventMeasure [MeasurableSpace S] (P : ℝ → Kernel S S) (lam : ℝ)
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B)) (x : S) :
    resolventKernel P lam hmeas x = resolventMeasure P lam x := rfl

/-- `resolventKernel P lam hmeas` is a Markov kernel for `lam > 0` and Markov `P`. -/
theorem isMarkovKernel_resolventKernel [MeasurableSpace S] {P : ℝ → Kernel S S} {lam : ℝ}
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B))
    (hlam : 0 < lam) (hP : ∀ t > 0, IsMarkovKernel (P t)) :
    IsMarkovKernel (resolventKernel P lam hmeas) := ⟨fun _ ↦
  isProbabilityMeasure_resolventMeasure hlam hP
    ((Measure.measurable_of_measurable_coe _ hmeas).comp
      (measurable_id.prodMk measurable_const)).aemeasurable⟩

/-- Any finite measure invariant under all `P t` (`t > 0`) is invariant under `resolventKernel`. -/
theorem invariant_resolventKernel [MeasurableSpace S] {P : ℝ → Kernel S S} {lam : ℝ}
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B))
    (hlam : 0 < lam) {μ : Measure S} [IsFiniteMeasure μ] (hμ : ∀ t > 0, (P t).Invariant μ) :
    (resolventKernel P lam hmeas).Invariant μ := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  ext B hB
  rw [Measure.bind_apply hB (resolventKernel P lam hmeas).aemeasurable]
  have hP_un : Measurable (Function.uncurry (fun t x ↦ (P t x : Measure S))) :=
    Measure.measurable_of_measurable_coe _ hmeas
  have hfun : ∀ x, resolventKernel P lam hmeas x B = ∫⁻ t, P t x B ∂(expMeasure lam) := fun x ↦
    Measure.bind_apply hB (hP_un.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hsw : AEMeasurable (Function.uncurry fun x t ↦ P t x B) (μ.prod (expMeasure lam)) :=
    ((hmeas B hB).comp measurable_swap).aemeasurable
  rw [lintegral_congr hfun, lintegral_lintegral_swap hsw]
  have hae : (fun t ↦ ∫⁻ x, P t x B ∂μ) =ᵐ[expMeasure lam] fun _ ↦ μ B := by
    filter_upwards [ae_pos_expMeasure lam] with t ht
    rw [← Measure.bind_apply hB (P t).aemeasurable, (hμ t ht).def]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- **Accessibility of a point `x₀`** for `P : ℝ → Kernel S S`: from every state `x`, every open
neighborhood `U` of `x₀` has a.e. strongly measurable `(P · x).real U` on `(0, ∞)` and
`0 < resolventProb P lam x U` for all `lam > 0`. -/
def IsAccessibleTo [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → Kernel S S) (x₀ : S) : Prop :=
  ∀ x : S, ∀ U : Set S, IsOpen U → x₀ ∈ U → ∀ lam > 0,
    AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0)) ∧
      0 < resolventProb P lam x U

/-- Definitional unfolding of `ProbabilityTheory.IsAccessibleTo`. -/
theorem isAccessibleTo_def [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → Kernel S S) (x₀ : S) : IsAccessibleTo P x₀ =
      (∀ x : S, ∀ U : Set S, IsOpen U → x₀ ∈ U → ∀ lam > 0,
        AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0)) ∧
          0 < resolventProb P lam x U) := rfl

/-- Characterization of `ProbabilityTheory.IsAccessibleTo`. -/
@[simp, grind =]
theorem isAccessibleTo_iff [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} : IsAccessibleTo P x₀ ↔
      ∀ x : S, ∀ U : Set S, IsOpen U → x₀ ∈ U → ∀ lam > 0,
        AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0)) ∧
          0 < resolventProb P lam x U := Iff.rfl

/-- Measurability projection of `IsAccessibleTo`. -/
theorem IsAccessibleTo.aestronglyMeasurable [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} (h : IsAccessibleTo P x₀) (x : S) {U : Set S}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) {lam : ℝ} (hlam : 0 < lam) :
    AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0)) :=
  (h x U hU hx₀ lam hlam).1

/-- Strict resolvent positivity projection of `IsAccessibleTo`. -/
theorem IsAccessibleTo.resolventProb_pos [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} (h : IsAccessibleTo P x₀) (x : S) {U : Set S}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) {lam : ℝ} (hlam : 0 < lam) :
    0 < resolventProb P lam x U := (h x U hU hx₀ lam hlam).2

/-- `IsAccessibleTo` implies strict positivity of `resolventENNProb P lam x U`. -/
theorem IsAccessibleTo.resolventENNProb_pos [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} (h : IsAccessibleTo P x₀) (hP : ∀ t > 0, IsMarkovKernel (P t))
    (x : S) {U : Set S} (hU : IsOpen U) (hx₀ : x₀ ∈ U) {lam : ℝ} (hlam : 0 < lam) :
    0 < resolventENNProb P lam x U := by
  rw [← ofReal_resolventProb_eq_resolventENNProb hlam hP (h.aestronglyMeasurable x hU hx₀ hlam)]
  exact ENNReal.ofReal_pos.mpr (h.resolventProb_pos x hU hx₀ hlam)

/-- Equivalence between `IsAccessibleTo` and positivity of `resolventENNProb`. -/
theorem isAccessibleTo_iff_resolventENNProb_pos [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hsm : ∀ x : S, ∀ U : Set S, IsOpen U → x₀ ∈ U →
      AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0))) :
    IsAccessibleTo P x₀ ↔
      ∀ x : S, ∀ U : Set S, IsOpen U → x₀ ∈ U → ∀ lam > 0, 0 < resolventENNProb P lam x U := by
  refine ⟨fun h x U hU hx₀ lam hlam ↦ h.resolventENNProb_pos hP x hU hx₀ hlam,
    fun h x U hU hx₀ lam hlam ↦ ⟨hsm x U hU hx₀, ?_⟩⟩
  have hpos := h x U hU hx₀ lam hlam
  rwa [← ofReal_resolventProb_eq_resolventENNProb hlam hP (hsm x U hU hx₀),
    ENNReal.ofReal_pos] at hpos

/-- Equivalence between `IsAccessibleTo` and positivity of `resolventMeasure P lam x U`. -/
theorem isAccessibleTo_iff_resolventMeasure_pos [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {P : ℝ → Kernel S S} {x₀ : S} (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hmeas : ∀ x : S, AEMeasurable (fun t ↦ P t x) (volume.restrict (Set.Ioi 0))) :
    IsAccessibleTo P x₀ ↔
      ∀ x : S, ∀ U : Set S, IsOpen U → x₀ ∈ U → ∀ lam > 0, 0 < resolventMeasure P lam x U := by
  rw [isAccessibleTo_iff_resolventENNProb_pos hP fun x U hU _ ↦
    ((Measure.measurable_coe hU.measurableSet).comp_aemeasurable
      (hmeas x)).ennreal_toReal.aestronglyMeasurable]
  refine forall₅_congr fun x U hU _ _ ↦ forall_congr' fun _ ↦ ?_
  rw [resolventMeasure_apply_eq_resolventENNProb hU.measurableSet (hmeas x)]

/-- **Interval-positivity criterion for accessibility**: positivity on `[T₀, T₀ + δ]` (`T₀, δ > 0`)
for every state `x` and open neighborhood `U` of `x₀` implies `IsAccessibleTo P x₀`. -/
theorem isAccessibleTo_of_forall_nhds_exists_Icc_pos [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hacc : ∀ x : S, ∀ U : Set S, IsOpen U → x₀ ∈ U →
      AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0)) ∧
        ∃ T₀ > 0, ∃ δ > 0, ∀ t ∈ Set.Icc T₀ (T₀ + δ), 0 < (P t x).real U) :
    IsAccessibleTo P x₀ := by
  intro x U hU hx₀ lam hlam
  obtain ⟨hsm, T₀, hT₀, δ, hδ, hpos⟩ := hacc x U hU hx₀
  refine ⟨hsm, mul_pos hlam ?_⟩
  have hint := integrableOn_exp_mul_measureReal hlam hP hsm
  have hsub : Set.Icc T₀ (T₀ + δ) ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hT₀ ht.1
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hint
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hsub.eventuallySubset)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg) (hint.mono_set hsub)]
  have hvol : 0 < volume (Set.Icc T₀ (T₀ + δ)) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  exact hvol.trans_le (measure_mono (subset_inter
    (fun t ht ↦ (mul_pos (Real.exp_pos _) (hpos t ht)).ne') subset_rfl))

/-- Every topologically irreducible Markov kernel family makes every point `x₀ : S` accessible. -/
theorem IsTopologicallyIrreducible.isAccessibleTo [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} (hP_irred : IsTopologicallyIrreducible P)
    (hP_markov : ∀ t > 0, IsMarkovKernel (P t))
    (hsm : ∀ x : S, ∀ U : Set S, IsOpen U →
      AEStronglyMeasurable (fun t ↦ (P t x).real U) (volume.restrict (Set.Ioi 0)))
    (x₀ : S) : IsAccessibleTo P x₀ :=
  isAccessibleTo_of_forall_nhds_exists_Icc_pos hP_markov fun x U hU hx₀ ↦
    ⟨hsm x U hU, 1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have : IsMarkovKernel (P t) := hP_markov t ht_pos
      exact hP_irred.apply_real_pos ht_pos x hU ⟨x₀, hx₀⟩⟩

end ResolventAndAccessibility

/-! ### 2. The $e$-Property -/

section EProperty

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]

/-- **The $e$-property** (`HasEProperty`): equicontinuity of `x ↦ ∫ z, f z ∂(P t x)` uniformly in
`t ≥ 0` for every bounded Lipschitz observable `f : S → ℝ`. -/
def HasEProperty (P : ℝ → Kernel S S) : Prop :=
  ∀ (K : ℝ≥0) (f : S → ℝ), LipschitzWith K f → (∃ M : ℝ, ∀ z : S, |f z| ≤ M) →
    ∀ (x : S) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∀ y : S, dist y x < δ → ∀ t ≥ 0, |∫ z, f z ∂(P t y) - ∫ z, f z ∂(P t x)| < ε

/-- Definitional unfolding of `ProbabilityTheory.HasEProperty`. -/
theorem hasEProperty_def (P : ℝ → Kernel S S) : HasEProperty P =
    (∀ (K : ℝ≥0) (f : S → ℝ), LipschitzWith K f → (∃ M : ℝ, ∀ z : S, |f z| ≤ M) →
      ∀ (x : S) (ε : ℝ), 0 < ε →
        ∃ δ > 0, ∀ y : S, dist y x < δ → ∀ t ≥ 0,
          |∫ z, f z ∂(P t y) - ∫ z, f z ∂(P t x)| < ε) := rfl

/-- Characterization of `ProbabilityTheory.HasEProperty`. -/
@[simp, grind =]
theorem hasEProperty_iff {P : ℝ → Kernel S S} : HasEProperty P ↔
    ∀ (K : ℝ≥0) (f : S → ℝ), LipschitzWith K f → (∃ M : ℝ, ∀ z : S, |f z| ≤ M) →
      ∀ (x : S) (ε : ℝ), 0 < ε →
        ∃ δ > 0, ∀ y : S, dist y x < δ → ∀ t ≥ 0,
          |∫ z, f z ∂(P t y) - ∫ z, f z ∂(P t x)| < ε := Iff.rfl

/-- Uniform Lipschitz bound on transition expectations implies `HasEProperty`. -/
theorem hasEProperty_of_forall_lipschitz_le {P : ℝ → Kernel S S}
    (hle : ∀ (K : ℝ≥0) (f : S → ℝ), LipschitzWith K f → (∃ M : ℝ, ∀ z : S, |f z| ≤ M) →
      ∀ t ≥ 0, ∀ x y : S, |∫ z, f z ∂(P t y) - ∫ z, f z ∂(P t x)| ≤ (K : ℝ) * dist y x) :
    HasEProperty P := by
  intro K f hf hbdd x ε hε
  refine ⟨ε / ((K : ℝ) + 1), div_pos hε (by positivity), fun y hy t ht ↦ ?_⟩
  have h2 : (K : ℝ) * dist y x < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt
      (mul_lt_mul_of_pos_left hy (by positivity))
  rw [mul_div_cancel₀ _ (by positivity : ((K : ℝ) + 1) ≠ 0)] at h2
  exact (hle K f hf hbdd t ht x y).trans_lt h2

/-- **Coupled $L^2$ non-expansiveness implies `HasEProperty`**: if `P t x` and `P t y` admit a
coupling `(X, Y)` with `∫ dist (X ω) (Y ω) ^ 2 ∂prob ≤ dist x y ^ 2`, then `HasEProperty P`. -/
theorem hasEProperty_of_coupled_sq_le [OpensMeasurableSpace S] {P : ℝ → Kernel S S}
    (hP : ∀ t ≥ 0, IsMarkovKernel (P t))
    (hcoup : ∀ (t : ℝ), 0 ≤ t → ∀ (x y : S),
      ∃ (Ω : Type*) (_ : MeasurableSpace Ω) (prob : Measure Ω) (_ : IsProbabilityMeasure prob)
        (X Y : Ω → S),
        Measurable X ∧ Measurable Y ∧ prob.map X = P t x ∧ prob.map Y = P t y ∧
        Integrable (fun ω ↦ dist (X ω) (Y ω) ^ 2) prob ∧
        ∫ ω, dist (X ω) (Y ω) ^ 2 ∂prob ≤ dist x y ^ 2) :
    HasEProperty P := by
  refine hasEProperty_of_forall_lipschitz_le fun K f hf ⟨M, hM⟩ t ht x y ↦ ?_
  obtain ⟨Ω, _, prob, _, X, Y, hX, hY, hmapX, hmapY, hd2_int, hd2_le⟩ := hcoup t ht x y
  have hf_meas : Measurable f := hf.continuous.measurable
  have hfx_int : Integrable (fun ω ↦ f (X ω)) prob :=
    Integrable.of_bound (hf_meas.comp hX).aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hM _))
  have hfy_int : Integrable (fun ω ↦ f (Y ω)) prob :=
    Integrable.of_bound (hf_meas.comp hY).aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hM _))
  let d : Ω → ℝ := fun ω ↦ dist (X ω) (Y ω)
  have hd_sm : AEStronglyMeasurable d prob := by
    have hd_eq : d = fun ω ↦ Real.sqrt (d ω ^ 2) := funext fun _ ↦ (Real.sqrt_sq dist_nonneg).symm
    rw [hd_eq]; exact (Real.continuous_sqrt.measurable.comp_aemeasurable
      hd2_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hd_int : Integrable d prob :=
    ((integrable_const (1 : ℝ)).add hd2_int).mono' hd_sm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; dsimp only [Pi.add_apply, d]
      nlinarith [sq_nonneg (dist (X ω) (Y ω) - 1)])
  let m : ℝ := ∫ ω, d ω ∂prob
  have hm_nonneg : 0 ≤ m := integral_nonneg fun _ ↦ dist_nonneg
  have hvar_nonneg : 0 ≤ ∫ ω, (d ω - m) ^ 2 ∂prob := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ ω, (d ω - m) ^ 2 ∂prob = ∫ ω, d ω ^ 2 ∂prob - m ^ 2 := by
    have hfun : (fun ω ↦ (d ω - m) ^ 2) =
        fun ω ↦ (d ω ^ 2 - 2 * m * d ω) + m ^ 2 := funext fun _ ↦ by ring
    rw [hfun, integral_add (f := fun ω ↦ d ω ^ 2 - 2 * m * d ω) (g := fun _ ↦ m ^ 2)
        (hd2_int.sub (hd_int.const_mul (2 * m))) (integrable_const _),
      integral_sub (f := fun ω ↦ d ω ^ 2) (g := fun ω ↦ 2 * m * d ω)
        hd2_int (hd_int.const_mul (2 * m)),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul]
    change _ - 2 * m * m + m ^ 2 = _; ring
  have hm_le : m ≤ dist y x := by
    rw [← Real.sqrt_sq hm_nonneg, ← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt (by rw [dist_comm]; linarith)
  have : IsMarkovKernel (P t) := hP t ht
  rw [← hmapY, ← hmapX, integral_map hY.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hX.aemeasurable hf_meas.aestronglyMeasurable, ← integral_sub hfy_int hfx_int]
  calc |∫ ω, (f (Y ω) - f (X ω)) ∂prob|
      ≤ ∫ ω, (K : ℝ) * d ω ∂prob := abs_integral_le_integral_abs.trans <|
        integral_mono (hfy_int.sub hfx_int).abs (hd_int.const_mul K) fun ω ↦ by
          simpa only [Real.dist_eq, d, dist_comm (X ω) (Y ω)] using hf.dist_le_mul (Y ω) (X ω)
    _ = (K : ℝ) * m := integral_const_mul _ _
    _ ≤ (K : ℝ) * dist y x := mul_le_mul_of_nonneg_left hm_le K.coe_nonneg

end EProperty

/-! ### 3. Kapica–Ślęczka–Tułecki Uniqueness Theorem -/

section Uniqueness

section MarkovL2

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_of_bdd {ν : Measure S} [IsFiniteMeasure ν] {g : S → ℝ}
    (hg : Measurable g) {M : ℝ} (hbdd : ∀ x, |g x| ≤ M) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd x))

private lemma abs_integral_prob_le {ν : Measure S} [IsProbabilityMeasure ν] {g : S → ℝ}
    (hg : Measurable g) {M : ℝ} (hbdd : ∀ x, |g x| ≤ M) : |∫ x, g x ∂ν| ≤ M :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono (integrable_of_bdd hg hbdd).abs (integrable_const M) hbdd).trans_eq
      (by simp [Measure.real, measure_univ])

private lemma eLpNorm_markov_le {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S}
    (hμ : κ.Invariant μ) {g : S → ℝ} (hg : StronglyMeasurable g) :
    eLpNorm (fun x ↦ ∫ y, g y ∂κ x) 2 μ ≤ eLpNorm g 2 μ := by
  have hpt : ∀ x : S, ‖∫ y, g y ∂κ x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂κ x := fun x ↦ by
    have h1 : ‖∫ y, g y ∂κ x‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ ∂κ x := by
      by_cases hi : Integrable g (κ x)
      · exact eNorm_integral_le_lintegral_eNorm g
      · rw [integral_undef hi, eNorm_zero]; exact zero_le
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := κ x) (f := g) (p := 1) (q := 2)
      (by norm_num)
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at hle
    have h3 := ENNReal.rpow_le_rpow (h1.trans hle) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at h3
  have hlint : ∫⁻ x, ‖∫ y, g y ∂κ x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ := by
    refine (lintegral_mono hpt).trans_eq ?_
    have hcomp : ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂κ x ∂μ = ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂(κ ∘ₘ μ) := by
      rw [Measure.comp_eq_comp_const_apply,
        Kernel.lintegral_comp _ _ _ (hg.measurable.eNorm.pow_const _)]
      simp only [Kernel.const_apply]
    rw [hcomp, hμ.def]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg.integral_kernel.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_le_rpow hlint (by norm_num)

private lemma markovLp_congr_ae {κ : Kernel S S} {μ : Measure S}
    (hμ : κ.Invariant μ) {g₁ g₂ : S → ℝ} (heq : g₁ =ᵐ[μ] g₂) :
    (fun x ↦ ∫ y, g₁ y ∂κ x) =ᵐ[μ] (fun x ↦ ∫ y, g₂ y ∂κ x) := by
  have heq_comp : g₁ =ᵐ[κ ∘ₘ μ] g₂ := by rwa [hμ.def]
  rw [Measure.comp_eq_comp_const_apply] at heq_comp
  filter_upwards [Kernel.ae_ae_of_ae_comp heq_comp] with x hx using integral_congr_ae hx

private lemma markovLp_memLp {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S}
    (hμ : κ.Invariant μ) (g : Lp ℝ 2 μ) :
    MemLp (fun x ↦ ∫ y, (Lp.aestronglyMeasurable g).mk g y ∂κ x) 2 μ := by
  rw [memLp_iff_eLpNorm_of_pos (by norm_num)]
  exact (eLpNorm_markov_le hμ (Lp.aestronglyMeasurable g).stronglyMeasurable_mk).trans_lt
    ((eLpNorm_congr_ae (Lp.aestronglyMeasurable g).ae_eq_mk.symm) ▸ (Lp.memLp g).eLpNorm_lt_top)

private def markovLpOp {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S}
    [IsFiniteMeasure μ] (hμ : κ.Invariant μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (markovLp_memLp hμ g).toLp _
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        have hae : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable ((Lp.aestronglyMeasurable g).mk g) (κ x) :=
          fun g ↦ Measure.ae_integrable_of_integrable_comp <| by
            rw [hμ.def]; exact (((Lp.memLp g).ae_eq
              (Lp.aestronglyMeasurable g).ae_eq_mk).mono_exponent one_le_two).integrable le_rfl
        have hsum_ae :=
          ((Lp.aestronglyMeasurable (g₁ + g₂)).ae_eq_mk.symm.trans (Lp.coeFn_add g₁ g₂)).trans
            ((Lp.aestronglyMeasurable g₁).ae_eq_mk.add (Lp.aestronglyMeasurable g₂).ae_eq_mk)
        refine (markovLp_congr_ae hμ hsum_ae).trans (EventuallyEq.trans ?_
          (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm))
        filter_upwards [hae g₁, hae g₂] with x hx₁ hx₂ using integral_add hx₁ hx₂
      map_smul' := fun c g ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        have hsm_ae : (Lp.aestronglyMeasurable (c • g)).mk (c • g) =ᵐ[μ]
            fun y ↦ c * (Lp.aestronglyMeasurable g).mk g y :=
          ((Lp.aestronglyMeasurable (c • g)).ae_eq_mk.symm.trans (Lp.coeFn_smul c g)).trans
            ((Lp.aestronglyMeasurable g).ae_eq_mk.mono fun y hy ↦ by simp [hy])
        refine (markovLp_congr_ae hμ hsm_ae).trans (EventuallyEq.trans ?_
          (((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul c _).symm))
        filter_upwards with x using integral_const_mul c _ }
    1
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def, ENNReal.toReal_le_toReal
        (Lp.memLp _).eLpNorm_lt_top.ne (Lp.memLp g).eLpNorm_lt_top.ne,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (markovLp_memLp hμ g))]
      have hle := eLpNorm_markov_le hμ (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
      rwa [eLpNorm_congr_ae (Lp.aestronglyMeasurable g).ae_eq_mk.symm] at hle)

private lemma markovLpOp_apply_ae {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S}
    [IsFiniteMeasure μ] (hμ : κ.Invariant μ) (g : Lp ℝ 2 μ) {f : S → ℝ} (hf : g =ᵐ[μ] f) :
    (markovLpOp hμ g : S → ℝ) =ᵐ[μ] fun x ↦ ∫ y, f y ∂κ x :=
  (MemLp.coeFn_toLp (markovLp_memLp hμ g)).trans
    (markovLp_congr_ae hμ ((Lp.aestronglyMeasurable g).ae_eq_mk.symm.trans hf))

private lemma markovLpOp_iterate_apply_ae {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S}
    [IsFiniteMeasure μ] (hμ : κ.Invariant μ) {f : S → ℝ} (hf : Measurable f)
    {M : ℝ} (hbdd : ∀ x, |f x| ≤ M) (hfLp : MemLp f 2 μ) (k : ℕ) :
    ((markovLpOp hμ)^[k] (hfLp.toLp f) : S → ℝ) =ᵐ[μ] fun x ↦ ∫ y, f y ∂((κ ^ k) x) := by
  induction k with
  | zero =>
    refine (MemLp.coeFn_toLp _).trans (ae_of_all _ fun x ↦ ?_); dsimp only
    have h0 : (κ ^ 0 : Kernel S S) x = Measure.dirac x := by simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, integral_dirac' _ x hf.stronglyMeasurable]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (markovLpOp_apply_ae hμ _ ih).trans (ae_of_all _ fun x ↦ ?_); dsimp only
    have hstep : (κ ^ (k + 1) : Kernel S S) x = (κ x).bind (κ ^ k) := by
      rw [pow_succ]; exact Kernel.comp_apply (κ ^ k) κ x
    rw [hstep, Measure.integral_bind (κ ^ k).aemeasurable (integrable_of_bdd hf hbdd)]

private lemma invariant_restrict_of_ae_mem {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S}
    [IsFiniteMeasure μ] (hμ : κ.Invariant μ) {B : Set S} (hB : MeasurableSet B)
    (hmem : ∀ᵐ x ∂μ, x ∈ B → κ x B = 1) : κ.Invariant (μ.restrict B) := by
  have hinv_B : ∫⁻ x, κ x B ∂μ = μ B := by rw [← Measure.bind_apply hB κ.aemeasurable, hμ.def]
  have hon_B : ∫⁻ x in B, κ x B ∂μ = μ B := by
    rw [setLIntegral_congr_fun_ae hB (by filter_upwards [hmem] with x hx hBx using hx hBx),
      setLIntegral_one]
  have hsplit : ∫⁻ x in Bᶜ, κ x B ∂μ + μ B = 0 + μ B := by
    rw [zero_add]; nth_rw 1 [← hon_B]; rw [add_comm, lintegral_add_compl _ hB, hinv_B]
  have hnot : ∀ᵐ x ∂μ, x ∉ B → κ x B = 0 := by
    filter_upwards [(setLIntegral_eq_zero_iff hB.compl (κ.measurable_coe hB)).mp
      ((ENNReal.add_left_inj (measure_ne_top μ B)).mp hsplit)] with x hx hnotMem using hx hnotMem
  ext A hA
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.restrict_apply hA]
  have hon : ∫⁻ x in B, κ x A ∂μ = ∫⁻ x in B, κ x (A ∩ B) ∂μ := by
    refine setLIntegral_congr_fun_ae hB ?_
    filter_upwards [hmem] with x hx hBx
    rw [← measure_inter_add_sdiff A hB, measure_mono_null (s := A \ B) (fun _ hy ↦ hy.2)
      ((prob_compl_eq_zero_iff hB).mpr (hx hBx)), add_zero]
  have hoff : ∫⁻ x in Bᶜ, κ x (A ∩ B) ∂μ = 0 :=
    (setLIntegral_eq_zero_iff hB.compl (κ.measurable_coe (hA.inter hB))).mpr
      (by filter_upwards [hnot] with x hx hBx using measure_mono_null inter_subset_right (hx hBx))
  rw [hon, ← add_zero (∫⁻ x in B, _ ∂μ), ← hoff, lintegral_add_compl _ hB,
    ← Measure.bind_apply (hA.inter hB) κ.aemeasurable, hμ.def]

end MarkovL2

section ResolventMixture

private noncomputable def convExp : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => ((convExp k).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)

private lemma isProbabilityMeasure_convExp (k : ℕ) : IsProbabilityMeasure (convExp k) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | succ k ih =>
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    exact (Measure.isProbabilityMeasure_map_iff measurable_add.aemeasurable).mpr inferInstance

private lemma ae_nonneg_convExp (k : ℕ) : ∀ᵐ s ∂(convExp k), 0 ≤ s := by
  induction k with
  | zero => simp [convExp]
  | succ k ih =>
    have : IsProbabilityMeasure (convExp k) := isProbabilityMeasure_convExp k
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    refine (ae_map_iff measurable_add.aemeasurable
      (measurableSet_le measurable_const measurable_id)).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ih,
      Measure.quasiMeasurePreserving_snd.ae ((ae_pos_expMeasure 1).mono fun _ ht ↦ ht.le)]
      with p hp1 hp2 using add_nonneg hp1 hp2

private lemma integral_resolvent_pow_eq_convExp {S : Type*} [MeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B))
    {f : S → ℝ} (hf : Measurable f) {M : ℝ} (hbdd : ∀ x, |f x| ≤ M) (k : ℕ) (x : S) :
    ∫ y, f y ∂(((resolventKernel P 1 hmeas) ^ k) x) =
      ∫ s, (∫ y, f y ∂(P s x)) ∂(convExp k) := by
  let κ := resolventKernel P 1 hmeas
  have hP_un : Measurable (Function.uncurry (fun t x ↦ (P t x : Measure S))) :=
    Measure.measurable_of_measurable_coe _ hmeas
  have hmeas_x : ∀ z : S, Measurable (fun t ↦ P t z) := fun z ↦
    hP_un.comp (measurable_id.prodMk measurable_const)
  have : IsMarkovKernel κ :=
    isMarkovKernel_resolventKernel hmeas zero_lt_one fun t ht ↦ hP.isMarkovKernel ht.le
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsm_all : ∀ (g : S → ℝ), Measurable g → ∀ z,
      StronglyMeasurable (fun s ↦ ∫ y, g y ∂(P s z)) := fun g hg z ↦
    hg.stronglyMeasurable.integral_kernel (κ := ⟨fun t ↦ P t z, hmeas_x z⟩)
  induction k generalizing f with
  | zero =>
    have h0 : (κ ^ 0 : Kernel S S) x = Measure.dirac x := by simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, convExp, integral_dirac' _ x hf.stronglyMeasurable,
      integral_dirac' _ 0 (hsm_all f hf x), hP.zero_eq_id, Kernel.id_apply,
      integral_dirac' _ x hf.stronglyMeasurable]
  | succ k ih =>
    have : IsProbabilityMeasure (convExp k) := isProbabilityMeasure_convExp k
    let g₁ : S → ℝ := fun y ↦ ∫ z, f z ∂(κ y)
    have hstep : (κ ^ (k + 1) : Kernel S S) x = ((κ ^ k) x).bind κ := by
      rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ k) x
    rw [hstep, Measure.integral_bind κ.aemeasurable (integrable_of_bdd hf hbdd)]
    change ∫ y, g₁ y ∂((κ ^ k) x) = _
    rw [ih hf.stronglyMeasurable.integral_kernel.measurable (fun _ ↦ abs_integral_prob_le hf hbdd)]
    have hF_joint : ∀ s : ℝ, 0 ≤ s →
        ∫ y, g₁ y ∂(P s x) = ∫ t, (∫ z, f z ∂(P (s + t) x)) ∂(expMeasure 1) := fun s hs ↦ by
      have : IsMarkovKernel (P s) := hP.isMarkovKernel hs
      have hκ_eq : g₁ = fun z ↦ ∫ t, (∫ y, f y ∂(P t z)) ∂(expMeasure 1) := funext fun z ↦ by
        have : IsProbabilityMeasure ((expMeasure 1).bind fun t ↦ P t z) :=
          isProbabilityMeasure_resolventMeasure zero_lt_one (fun t ht ↦ hP.isMarkovKernel ht.le)
            (hmeas_x z).aemeasurable
        exact Measure.integral_bind (hmeas_x z).aemeasurable (integrable_of_bdd hf hbdd)
      rw [hκ_eq]
      let K_pair : Kernel (S × ℝ) S := ⟨fun p : S × ℝ ↦ P p.2 p.1, hP_un.comp measurable_swap⟩
      have hH_ae : ∀ᵐ p : S × ℝ ∂((P s x).prod (expMeasure 1)),
          ‖∫ z, f z ∂(P p.2 p.1)‖ ≤ M := by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_pos_expMeasure 1)] with p hp
        have : IsMarkovKernel (P p.2) := hP.isMarkovKernel hp.le
        exact (Real.norm_eq_abs _).trans_le (abs_integral_prob_le hf hbdd)
      rw [integral_integral_swap (Integrable.of_bound
        (hf.stronglyMeasurable.integral_kernel (κ := K_pair)).aestronglyMeasurable M hH_ae)]
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_expMeasure 1] with t ht
      have : IsMarkovKernel (P t) := hP.isMarkovKernel ht.le
      have : IsMarkovKernel (P (s + t)) := hP.isMarkovKernel (add_nonneg hs ht.le)
      have hint_st : Integrable f (P (s + t) x) := integrable_of_bdd hf hbdd
      rw [hP.comp_apply hs ht.le x] at hint_st ⊢
      exact (Measure.integral_bind (P t).aemeasurable hint_st).symm
    rw [integral_congr_ae ((ae_nonneg_convExp k).mono hF_joint)]
    let Φ : ℝ → ℝ := fun u ↦ ∫ z, f z ∂(P u x)
    have hΦ_sm : StronglyMeasurable Φ := hsm_all f hf x
    have hae_u := ae_nonneg_convExp (k + 1); rw [convExp] at hae_u
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Φ (p.1 + p.2))
        ((convExp k).prod (expMeasure 1)) :=
      (integrable_map_measure hΦ_sm.aestronglyMeasurable measurable_add.aemeasurable).mp
        (Integrable.of_bound hΦ_sm.aestronglyMeasurable M (hae_u.mono fun u hu ↦ by
          have : IsMarkovKernel (P u) := hP.isMarkovKernel hu
          exact (Real.norm_eq_abs _).trans_le (abs_integral_prob_le hf hbdd)))
    change ∫ s, (∫ t, Φ (s + t) ∂(expMeasure 1)) ∂(convExp k) = ∫ s, Φ s ∂(convExp (k + 1))
    rw [← integral_prod _ hint_prod, convExp,
      integral_map measurable_add.aemeasurable hΦ_sm.aestronglyMeasurable]

private lemma equicontinuous_resolvent_pow_at {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B))
    (hE : HasEProperty P) {K : ℝ≥0} {f : S → ℝ} (hf : LipschitzWith K f)
    {M : ℝ} (hbdd : ∀ x, |f x| ≤ M) {x₀ : S} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, ∀ k : ℕ,
      |∫ z, f z ∂(((resolventKernel P 1 hmeas) ^ k) y) -
        ∫ z, f z ∂(((resolventKernel P 1 hmeas) ^ k) x₀)| ≤ ε := by
  obtain ⟨δ, hδ, hlip⟩ := hE K f hf ⟨M, hbdd⟩ x₀ ε hε
  refine ⟨δ, hδ, fun y hy k ↦ ?_⟩
  have hf_meas : Measurable f := hf.continuous.measurable
  have : IsProbabilityMeasure (convExp k) := isProbabilityMeasure_convExp k
  have hP_un : Measurable (Function.uncurry (fun t x ↦ (P t x : Measure S))) :=
    Measure.measurable_of_measurable_coe _ hmeas
  have hint_pt : ∀ z : S, Integrable (fun s ↦ ∫ w, f w ∂(P s z)) (convExp k) := fun z ↦ by
    let κz : Kernel ℝ S := ⟨fun t ↦ P t z, hP_un.comp (measurable_id.prodMk measurable_const)⟩
    exact Integrable.of_bound (hf_meas.stronglyMeasurable.integral_kernel
      (κ := κz)).aestronglyMeasurable M ((ae_nonneg_convExp k).mono fun s hs ↦ by
        have : IsMarkovKernel (P s) := hP.isMarkovKernel hs
        exact (Real.norm_eq_abs _).trans_le (abs_integral_prob_le hf_meas hbdd))
  rw [integral_resolvent_pow_eq_convExp hP hmeas hf_meas hbdd k y,
    integral_resolvent_pow_eq_convExp hP hmeas hf_meas hbdd k x₀,
    ← integral_sub (hint_pt y) (hint_pt x₀)]
  exact abs_integral_le_integral_abs.trans <|
    (integral_mono_ae ((hint_pt y).sub (hint_pt x₀)).abs (integrable_const ε)
      ((ae_nonneg_convExp k).mono fun s hs ↦ (hlip y (Metric.mem_ball.mp hy) s hs).le)).trans_eq
      (by simp [Measure.real, measure_univ])

end ResolventMixture

section UniquenessTheorem

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma exists_bounded_lipschitz_integral_ne {μ₁ μ₂ : Measure S}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (hne : μ₁ ≠ μ₂) :
    ∃ (K : ℝ≥0) (f : S → ℝ) (M : ℝ),
      LipschitzWith K f ∧ (∀ x, |f x| ≤ M) ∧ ∫ x, f x ∂μ₁ ≠ ∫ x, f x ∂μ₂ := by
  by_contra hcon; push Not at hcon
  have hclosed : ∀ {F : Set S}, IsClosed F → μ₁ F = μ₂ F := fun {F} hF ↦ by
    have hlim₁ := tendsto_integral_thickenedIndicator_of_isClosed μ₁ hF
      (δs := fun n : ℕ ↦ (1 : ℝ) / (n + 1)) (fun _ ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq_n : ∀ n : ℕ,
        ∫ x, (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ) ∂μ₁ =
        ∫ x, (thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x : ℝ) ∂μ₂ :=
      fun n ↦ hcon _ _ 1
        (lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F)
        fun _ ↦ by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact thickenedIndicator_le_one _ _ _
    simp_rw [heq_n] at hlim₁
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ F) (measure_ne_top μ₂ F)).mp
      (tendsto_nhds_unique hlim₁ (tendsto_integral_thickenedIndicator_of_isClosed μ₂ hF
        (δs := fun n : ℕ ↦ (1 : ℝ) / (n + 1)) (fun _ ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat))
  exact hne <| ext_of_generate_finite _
    (by rw [BorelSpace.measurable_eq (α := S), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed (fun _ hF ↦ hclosed hF) (hclosed isClosed_univ)

omit [MetricSpace S] [BorelSpace S] in
private lemma sublevel_pos_of_integral_eq {ν : Measure S} [IsProbabilityMeasure ν]
    {g : S → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ x, |g x| ≤ M) :
    0 < ν {x | g x ≤ ∫ z, g z ∂ν} := by
  let c := ∫ z, g z ∂ν
  by_contra h0
  have hgt : ∀ᵐ x ∂ν, 0 < g x - c := ae_iff.mpr <| by
    have heq : {x | ¬ 0 < g x - c} = {x | g x ≤ c} := by ext x; simp [sub_pos]
    rw [heq]; exact le_antisymm (not_lt.mp h0) zero_le
  have hpos_int : 0 < ∫ x, (g x - c) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hgt.mono fun _ h ↦ h.le)
      ((integrable_of_bdd hg hbdd).sub (integrable_const c))]
    have hm_supp : MeasurableSet (Function.support fun x ↦ g x - c) :=
      measurableSet_support (hg.sub measurable_const)
    rw [(prob_compl_eq_zero_iff hm_supp).mp (ae_iff.mp (hgt.mono fun _ h ↦ h.ne'))]
    exact zero_lt_one
  rw [integral_sub (integrable_of_bdd hg hbdd) (integrable_const c), integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self] at hpos_int
  exact lt_irrefl 0 hpos_int

omit [MetricSpace S] [BorelSpace S] in
private lemma pos_inter_of_invariant_restrict {κ : Kernel S S} {ν : Measure S}
    {B U : Set S} (hU : MeasurableSet U) (hinv : κ.Invariant (ν.restrict B))
    (hB_pos : 0 < ν B) (hκU : ∀ x, 0 < κ x U) : 0 < ν (U ∩ B) := by
  rw [← Measure.restrict_apply hU, ← hinv.def, Measure.bind_apply hU κ.aemeasurable]
  by_contra h0
  have hnull : (ν.restrict B) univ = 0 := measure_mono_null (fun x _ ↦ (hκU x).ne')
    (ae_iff.mp ((lintegral_eq_zero_iff (κ.measurable_coe hU)).mp
      (le_antisymm (not_lt.mp h0) zero_le)))
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hnull
  exact hB_pos.ne' hnull

/-- **Kapica–Ślęczka–Tułecki Invariant-Measure Uniqueness Theorem**: on a metric Borel space `S`,
let `P : ℝ → Kernel S S` be a jointly measurable continuous-time Markov semigroup satisfying the
$e$-property (`HasEProperty P`) and admitting at least one accessible point `x₀ : S`
(`IsAccessibleTo P x₀`). Then `P` admits at most one invariant probability measure. -/
theorem eq_of_hasEProperty_of_isAccessibleTo {P : ℝ → Kernel S S}
    (hP : IsMarkovSemigroup P)
    (hmeas : ∀ B, MeasurableSet B → Measurable (Function.uncurry fun t x ↦ P t x B))
    (hE : HasEProperty P) (hacc : ∃ x₀ : S, IsAccessibleTo P x₀)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ t ≥ 0, (P t).Invariant μ₁) (h₂ : ∀ t ≥ 0, (P t).Invariant μ₂) : μ₁ = μ₂ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := hacc
  obtain ⟨K₀, f₀, M₀, hf₀_lip, hf₀_bdd, hf₀_ne⟩ := exists_bounded_lipschitz_integral_ne hne
  obtain ⟨K, f, M, hf_lip, hf_bdd, hlt⟩ : ∃ (K : ℝ≥0) (f : S → ℝ) (M : ℝ),
      LipschitzWith K f ∧ (∀ x, |f x| ≤ M) ∧ ∫ x, f x ∂μ₁ < ∫ x, f x ∂μ₂ := by
    rcases lt_or_gt_of_ne hf₀_ne with hlt | hgt
    · exact ⟨K₀, f₀, M₀, hf₀_lip, hf₀_bdd, hlt⟩
    · exact ⟨K₀, -f₀, M₀, hf₀_lip.neg, fun x ↦ by simp [hf₀_bdd x], by
        simp only [Pi.neg_apply, integral_neg]; linarith⟩
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  let c₁ : ℝ := ∫ x, f x ∂μ₁
  let c₂ : ℝ := ∫ x, f x ∂μ₂
  have hM0 : 0 ≤ M := (abs_nonneg (f x₀)).trans (hf_bdd x₀)
  let κ := resolventKernel P 1 hmeas
  have : IsMarkovKernel κ :=
    isMarkovKernel_resolventKernel hmeas zero_lt_one fun t ht ↦ hP.isMarkovKernel ht.le
  have hκ₁ : κ.Invariant μ₁ := invariant_resolventKernel hmeas zero_lt_one fun t ht ↦ h₁ t ht.le
  have hκ₂ : κ.Invariant μ₂ := invariant_resolventKernel hmeas zero_lt_one fun t ht ↦ h₂ t ht.le
  let μ : Measure S := (2⁻¹ : ℝ≥0∞) • μ₁ + (2⁻¹ : ℝ≥0∞) • μ₂
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top⟩
  have hκμ : κ.Invariant μ := by
    rw [Kernel.Invariant, Measure.comp_add, Measure.comp_smul, Measure.comp_smul, hκ₁.def, hκ₂.def]
  have hμ₁_ac : μ₁ ≪ μ := fun s hs ↦ by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs
    exact hs.1.resolve_left (by norm_num)
  have hμ₂_ac : μ₂ ≪ μ := fun s hs ↦ by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs
    exact hs.2.resolve_left (by norm_num)
  let T := markovLpOp hκμ
  have hf_mem : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hf_bdd x))
  let fLp := hf_mem.toLp f
  let fbarLp : Lp ℝ 2 μ := (T.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto fLp
  have hmet : Tendsto (birkhoffAverage ℝ T _root_.id · fLp) atTop (𝓝 fbarLp) :=
    T.tendsto_birkhoffAverage_orthogonalProjection
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) fLp
  have hfbar_fixed : T fbarLp = fbarLp := by
    have hmem_eq : fbarLp ∈ LinearMap.eqLocus (T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) 1 :=
      ((T.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto fLp).property
    simpa [LinearMap.mem_eqLocus] using hmem_eq
  let A : ℕ → S → ℝ := fun n x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ y, f y ∂((κ ^ k) x)
  have hA_ae : ∀ n : ℕ, ((birkhoffAverage ℝ T _root_.id n fLp : Lp ℝ 2 μ) : S → ℝ) =ᵐ[μ] A n :=
    fun n ↦ by
      have hsum : ((∑ k ∈ Finset.range n, T^[k] fLp : Lp ℝ 2 μ) : S → ℝ) =ᵐ[μ]
          fun x ↦ ∑ k ∈ Finset.range n, ∫ y, f y ∂((κ ^ k) x) := by
        clear hmet; induction n with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
        | succ n ihn =>
          simp only [Finset.sum_range_succ]; refine (Lp.coeFn_add _ _).trans ?_
          filter_upwards [ihn, markovLpOp_iterate_apply_ae hκμ hf_meas hf_bdd hf_mem n]
            with x h1 h2; dsimp only [Pi.add_apply]; rw [h1, h2]
      refine (Lp.coeFn_smul ((n : ℝ)⁻¹) (∑ k ∈ Finset.range n, T^[k] fLp)).trans ?_
      filter_upwards [hsum] with x hx; dsimp only [Pi.smul_apply, A]; rw [smul_eq_mul, hx]
  let fbar₀ : S → ℝ := (Lp.aestronglyMeasurable fbarLp).mk fbarLp
  have htm : TendstoInMeasure μ A atTop fbar₀ := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ?_
    have h_eq : (fun n ↦ eLpNorm (A n - fbar₀) 2 μ) =
        fun n ↦ ENNReal.ofReal ‖birkhoffAverage ℝ T _root_.id n fLp - fbarLp‖ := funext fun n ↦ by
      rw [eLpNorm_congr_ae (((hA_ae n).symm.sub
          (Lp.aestronglyMeasurable fbarLp).ae_eq_mk.symm).trans (Lp.coeFn_sub _ _).symm),
        Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
    rw [h_eq]
    have hlim0 := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp hmet)
    rwa [ENNReal.ofReal_zero] at hlim0
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htm.exists_seq_tendsto_ae
  have hA_bdd : ∀ n x, |A n x| ≤ M := fun n x ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [A] using hM0
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc |A n x|
          = (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, ∫ y, f y ∂((κ ^ k) x)| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
        _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, M := mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ abs_integral_prob_le hf_meas hf_bdd))
            (inv_nonneg.mpr hnpos.le)
        _ = M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hnpos.ne', one_mul]
  let fbar : S → ℝ := fun x ↦ max (-M) (min M (fbar₀ x))
  have hfbar_meas : Measurable fbar := measurable_const.max
    (measurable_const.min (Lp.aestronglyMeasurable fbarLp).stronglyMeasurable_mk.measurable)
  have hfbar_bdd : ∀ x, |fbar x| ≤ M := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hfbar_ae_eq : fbar =ᵐ[μ] fbar₀ := by
    filter_upwards [hφ_ae] with x hx
    obtain ⟨hl, hr⟩ := abs_le.mp <| le_of_tendsto (continuous_abs.tendsto (fbar₀ x) |>.comp hx)
      (Eventually.of_forall fun j ↦ hA_bdd (φ j) x)
    simp [fbar, min_eq_right hr, max_eq_right hl]
  have hfbar_lp_eq : (fbarLp : S → ℝ) =ᵐ[μ] fbar :=
    (Lp.aestronglyMeasurable fbarLp).ae_eq_mk.trans hfbar_ae_eq.symm
  have hφ_ae_fbar : ∀ᵐ x ∂μ, Tendsto (fun j ↦ A (φ j) x) atTop (𝓝 (fbar x)) := by
    filter_upwards [hφ_ae, hfbar_ae_eq] with x hx heq using heq ▸ hx
  have hint_fbar_eq : ∀ (ν : Measure S) [IsProbabilityMeasure ν], ν ≪ μ → κ.Invariant ν →
      ∫ x, fbar x ∂ν = ∫ x, f x ∂ν := fun ν _ hac hκν ↦ by
    have hA_int : ∀ n ≥ 1, ∫ x, A n x ∂ν = ∫ x, f x ∂ν := fun n hn ↦ by
      have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have hterm : ∀ k : ℕ, Integrable (fun x ↦ ∫ y, f y ∂((κ ^ k) x)) ν := fun _ ↦
        Integrable.of_bound hf_meas.stronglyMeasurable.integral_kernel.aestronglyMeasurable M
          (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_integral_prob_le hf_meas hf_bdd))
      have hterm_eq : ∀ k : ℕ, ∫ x, (∫ y, f y ∂((κ ^ k) x)) ∂ν = ∫ x, f x ∂ν := fun k ↦ by
        have hint_f : Integrable f ((κ ^ k : Kernel S S) ∘ₘ ν) := by
          rw [hκν.pow_comp k]; exact integrable_of_bdd hf_meas hf_bdd
        rw [Measure.comp_eq_comp_const_apply] at hint_f
        have hcomp := (Kernel.integral_comp hint_f).symm
        simp only [Kernel.const_apply] at hcomp
        rw [hcomp, ← Measure.comp_eq_comp_const_apply, hκν.pow_comp k]
      simp_rw [A]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hterm k]
      simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hnpos, one_mul]
    exact tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun j ↦ (Measurable.const_mul (Finset.measurable_sum _ fun _ _ ↦
        hf_meas.stronglyMeasurable.integral_kernel.measurable) _).aestronglyMeasurable)
      (integrable_const M)
      (fun j ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hA_bdd (φ j) x))
      (hφ_ae_fbar.filter_mono hac.ae_le))
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun j hj ↦
        (hA_int (φ j) (hj.trans (hφ_mono.id_le j))).symm))
  have hc₁_eq : ∫ x, fbar x ∂μ₁ = c₁ := hint_fbar_eq μ₁ hμ₁_ac hκ₁
  have hc₂_eq : ∫ x, fbar x ∂μ₂ = c₂ := hint_fbar_eq μ₂ hμ₂_ac hκ₂
  have hfbar_harm : ∀ᵐ x ∂μ, ∫ y, fbar y ∂(κ x) = fbar x := by
    have h1 := markovLpOp_apply_ae hκμ fbarLp hfbar_lp_eq
    rw [hfbar_fixed] at h1
    filter_upwards [h1, hfbar_lp_eq] with x hx1 hx2 using hx1.symm.trans hx2
  have hfbar_sq_bdd : ∀ y, |fbar y ^ 2| ≤ M ^ 2 := fun y ↦ by
    rw [abs_sq]; exact sq_le_sq' (by linarith [abs_le.mp (hfbar_bdd y)]) (abs_le.mp (hfbar_bdd y)).2
  have hfbar_diff_bdd : ∀ x y, |(fbar y - fbar x) ^ 2| ≤ 4 * M ^ 2 := fun x y ↦ by
    rw [abs_sq]
    have h1 : |fbar y - fbar x| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hfbar_bdd y, hfbar_bdd x])
    nlinarith [abs_nonneg (fbar y - fbar x), sq_abs (fbar y - fbar x)]
  have hfbar_sq_zero : ∫ x, (∫ y, (fbar y - fbar x) ^ 2 ∂(κ x)) ∂μ = 0 := by
    have hexpand : (fun x ↦ ∫ y, (fbar y - fbar x) ^ 2 ∂(κ x)) =ᵐ[μ]
        fun x ↦ (∫ y, fbar y ^ 2 ∂(κ x)) - fbar x ^ 2 := by
      filter_upwards [hfbar_harm] with x hx
      have hfun : (fun y ↦ (fbar y - fbar x) ^ 2) =
          fun y ↦ (fbar y ^ 2 - 2 * fbar x * fbar y) + fbar x ^ 2 := funext fun _ ↦ by ring
      have hi_sq := integrable_of_bdd (hfbar_meas.pow_const 2) hfbar_sq_bdd (ν := κ x)
      have hi_lin := (integrable_of_bdd hfbar_meas hfbar_bdd (ν := κ x)).const_mul (2 * fbar x)
      rw [hfun, integral_add (f := fun y ↦ fbar y ^ 2 - 2 * fbar x * fbar y)
          (g := fun _ ↦ fbar x ^ 2) (hi_sq.sub hi_lin) (integrable_const _),
        integral_sub (f := fun y ↦ fbar y ^ 2) (g := fun y ↦ 2 * fbar x * fbar y) hi_sq hi_lin,
        integral_const_mul, integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul, hx]; ring
    rw [integral_congr_ae hexpand]
    have hint1 : Integrable (fun x ↦ ∫ y, fbar y ^ 2 ∂(κ x)) μ :=
      Integrable.of_bound
        (hfbar_meas.pow_const 2).stronglyMeasurable.integral_kernel.aestronglyMeasurable (M ^ 2)
        (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le
          (abs_integral_prob_le (hfbar_meas.pow_const 2) hfbar_sq_bdd))
    have hint2' : Integrable (fun y ↦ fbar y ^ 2) (κ ∘ₘ μ) := by
      rw [hκμ.def]; exact integrable_of_bdd (hfbar_meas.pow_const 2) hfbar_sq_bdd
    rw [Measure.comp_eq_comp_const_apply] at hint2'
    have hcomp_sq := Kernel.integral_comp hint2'; simp only [Kernel.const_apply] at hcomp_sq
    rw [← Measure.comp_eq_comp_const_apply, hκμ.def] at hcomp_sq
    rw [integral_sub hint1 (integrable_of_bdd (hfbar_meas.pow_const 2) hfbar_sq_bdd),
      ← hcomp_sq, sub_self]
  have hfbar_ae_const_k : ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), fbar y = fbar x := by
    have h2 : StronglyMeasurable (fun p : S × S ↦ (fbar p.2 - fbar p.1) ^ 2) :=
      (((hfbar_meas.comp measurable_snd).sub
        (hfbar_meas.comp measurable_fst)).pow_const 2).stronglyMeasurable
    have hint_diff : Integrable (fun x ↦ ∫ y, (fbar y - fbar x) ^ 2 ∂(κ x)) μ :=
      Integrable.of_bound (h2.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
        (4 * M ^ 2) (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
          (abs_integral_prob_le ((hfbar_meas.sub measurable_const).pow_const 2)
            (hfbar_diff_bdd x)))
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hint_diff).mp hfbar_sq_zero] with x hx
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_of_bdd ((hfbar_meas.sub measurable_const).pow_const 2)
        (hfbar_diff_bdd x) (ν := κ x))).mp hx] with y hy
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
  let B₁ : Set S := {x | fbar x ≤ c₁}
  let B₂ : Set S := {x | c₂ ≤ fbar x}
  have hB₁_meas : MeasurableSet B₁ := measurableSet_le hfbar_meas measurable_const
  have hB₂_meas : MeasurableSet B₂ := measurableSet_le measurable_const hfbar_meas
  have hB₁_pos : 0 < μ₁ B₁ := by
    simpa [B₁, hc₁_eq] using sublevel_pos_of_integral_eq hfbar_meas hfbar_bdd (ν := μ₁)
  have hB₂_pos : 0 < μ₂ B₂ := by
    have hneg := sublevel_pos_of_integral_eq (M := M) (g := fun x ↦ -fbar x) hfbar_meas.neg
      (fun x ↦ by rw [abs_neg]; exact hfbar_bdd x) (ν := μ₂)
    have hset : {x | -fbar x ≤ ∫ z, -fbar z ∂μ₂} = B₂ := by ext x; simp [B₂, integral_neg, hc₂_eq]
    rwa [hset] at hneg
  have hinv_B₁ : κ.Invariant (μ₁.restrict B₁) :=
    invariant_restrict_of_ae_mem hκ₁ hB₁_meas <| by
      filter_upwards [hfbar_ae_const_k.filter_mono hμ₁_ac.ae_le] with x hx hxB
      exact (prob_compl_eq_zero_iff hB₁_meas).mp
        (ae_iff.mp (hx.mono fun y hy ↦ by simpa [B₁, hy] using hxB))
  have hinv_B₂ : κ.Invariant (μ₂.restrict B₂) :=
    invariant_restrict_of_ae_mem hκ₂ hB₂_meas <| by
      filter_upwards [hfbar_ae_const_k.filter_mono hμ₂_ac.ae_le] with x hx hxB
      exact (prob_compl_eq_zero_iff hB₂_meas).mp
        (ae_iff.mp (hx.mono fun y hy ↦ by simpa [B₂, hy] using hxB))
  obtain ⟨δ, hδ, hequi⟩ :=
    equicontinuous_resolvent_pow_at hP hmeas hE hf_lip hf_bdd (show 0 < (c₂ - c₁) / 4 by linarith)
  let U : Set S := Metric.ball x₀ δ
  have hP_un : Measurable (Function.uncurry (fun t x ↦ (P t x : Measure S))) :=
    Measure.measurable_of_measurable_coe _ hmeas
  have hκ_U_pos : ∀ x : S, 0 < κ x U := fun x ↦ by
    have hreal : 0 < (κ x).real U := by
      rw [resolventKernel_eq_resolventMeasure,
        resolventMeasure_real_eq_resolventProb zero_lt_one (fun t ht ↦ hP.isMarkovKernel ht.le)
          (hP_un.comp (measurable_id.prodMk measurable_const)).aemeasurable
          Metric.isOpen_ball.measurableSet]
      exact hx₀.resolventProb_pos x Metric.isOpen_ball (Metric.mem_ball_self hδ) zero_lt_one
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hpick : ∀ (ν : Measure S) (B : Set S), ν ≪ μ → 0 < ν (U ∩ B) →
      ∃ y ∈ U ∩ B, Tendsto (fun j ↦ A (φ j) y) atTop (𝓝 (fbar y)) := fun ν B hac hpos ↦ by
    by_contra hno; push Not at hno
    exact hpos.ne' (measure_mono_null (s := U ∩ B)
      (t := {y | ¬ Tendsto (fun j ↦ A (φ j) y) atTop (𝓝 (fbar y))}) (fun y hy ↦ hno y hy)
      (ae_iff.mp (hφ_ae_fbar.filter_mono hac.ae_le)))
  obtain ⟨y₁, ⟨hy₁U, hy₁B⟩, hy₁_lim⟩ := hpick μ₁ B₁ hμ₁_ac
    (pos_inter_of_invariant_restrict Metric.isOpen_ball.measurableSet hinv_B₁ hB₁_pos hκ_U_pos)
  obtain ⟨y₂, ⟨hy₂U, hy₂B⟩, hy₂_lim⟩ := hpick μ₂ B₂ hμ₂_ac
    (pos_inter_of_invariant_restrict Metric.isOpen_ball.measurableSet hinv_B₂ hB₂_pos hκ_U_pos)
  have hdiff_A : ∀ j ≥ 1, |A (φ j) y₁ - A (φ j) y₂| ≤ (c₂ - c₁) / 2 := fun j hj ↦ by
    have hnpos : (0 : ℝ) < φ j := Nat.cast_pos.mpr (hj.trans (hφ_mono.id_le j))
    have heq : A (φ j) y₁ - A (φ j) y₂ =
        (φ j : ℝ)⁻¹ * ∑ k ∈ Finset.range (φ j),
          ((∫ z, f z ∂((κ ^ k) y₁) - ∫ z, f z ∂((κ ^ k) x₀)) +
            (∫ z, f z ∂((κ ^ k) x₀) - ∫ z, f z ∂((κ ^ k) y₂))) := by
      simp only [A]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    calc (φ j : ℝ)⁻¹ * |∑ k ∈ Finset.range (φ j),
            ((∫ z, f z ∂((κ ^ k) y₁) - ∫ z, f z ∂((κ ^ k) x₀)) +
              (∫ z, f z ∂((κ ^ k) x₀) - ∫ z, f z ∂((κ ^ k) y₂)))|
        ≤ (φ j : ℝ)⁻¹ * ∑ _ ∈ Finset.range (φ j), ((c₂ - c₁) / 4 + (c₂ - c₁) / 4) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ ?_)) (inv_nonneg.mpr hnpos.le)
          refine (abs_add_le _ _).trans (add_le_add (hequi y₁ hy₁U k) ?_)
          rw [abs_sub_comm]; exact hequi y₂ hy₂U k
      _ = (c₂ - c₁) / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hnpos.ne', one_mul]; ring
  have hdiff_lim : |fbar y₁ - fbar y₂| ≤ (c₂ - c₁) / 2 :=
    le_of_tendsto (hy₁_lim.sub hy₂_lim).abs ((eventually_ge_atTop 1).mono hdiff_A)
  have h1 : fbar y₁ ≤ c₁ := hy₁B
  have h2 : c₂ ≤ fbar y₂ := hy₂B
  linarith [le_abs_self (fbar y₂ - fbar y₁), abs_sub_comm (fbar y₁) (fbar y₂)]

end UniquenessTheorem

end Uniqueness

/-! ### 4. Feller Semigroups, Cesàro Time-Average Measures, and Krylov–Bogoliubov -/

section KrylovBogoliubov

variable {S : Type*}

/-- **Feller Markov semigroup**: `IsMarkovSemigroup P` with `IsFellerKernel (P t)` (`t ≥ 0`). -/
def IsFellerSemigroup [TopologicalSpace S] [MeasurableSpace S] (P : ℝ → Kernel S S) : Prop :=
  IsMarkovSemigroup P ∧ ∀ t ≥ 0, IsFellerKernel (P t)

/-- Definitional unfolding of `ProbabilityTheory.IsFellerSemigroup`. -/
theorem isFellerSemigroup_def [TopologicalSpace S] [MeasurableSpace S] (P : ℝ → Kernel S S) :
    IsFellerSemigroup P = (IsMarkovSemigroup P ∧ ∀ t ≥ 0, IsFellerKernel (P t)) := rfl

/-- Characterization of `ProbabilityTheory.IsFellerSemigroup` in simp-normal form. -/
@[simp, grind =]
theorem isFellerSemigroup_iff [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → Kernel S S} :
    IsFellerSemigroup P ↔
      ((∀ t ≥ 0, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
        ∀ s ≥ 0, ∀ t ≥ 0, P (s + t) = P t ∘ₖ P s) ∧
      ∀ t ≥ 0, ∀ f : BoundedContinuousFunction S ℝ, Continuous (fun x ↦ ∫ y, f y ∂P t x) := by
  simp [isFellerSemigroup_def]

/-- Markov-semigroup projection of `IsFellerSemigroup`. -/
theorem IsFellerSemigroup.isMarkovSemigroup [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsFellerSemigroup P) : IsMarkovSemigroup P := hP.1

/-- Feller-kernel projection of `IsFellerSemigroup` at `t ≥ 0`. -/
theorem IsFellerSemigroup.isFellerKernel [TopologicalSpace S] [MeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsFellerSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    IsFellerKernel (P t) := hP.2 t ht

/-- **Cesàro time-average measure** of `P` starting at `x₀` over `(0, T]`. -/
def semigroupCesaroMeasure [MeasurableSpace S] (P : ℝ → Kernel S S) (x₀ : S) (T : ℝ) : Measure S :=
  ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).bind (fun t ↦ P t x₀)

/-- Definitional unfolding of `ProbabilityTheory.semigroupCesaroMeasure`. -/
theorem semigroupCesaroMeasure_def [MeasurableSpace S] (P : ℝ → Kernel S S) (x₀ : S) :
    semigroupCesaroMeasure P x₀ =
      fun T ↦ ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).bind (fun t ↦ P t x₀) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.semigroupCesaroMeasure`. -/
@[simp, grind =]
theorem semigroupCesaroMeasure_apply [MeasurableSpace S] (P : ℝ → Kernel S S) (x₀ : S) (T : ℝ) :
    semigroupCesaroMeasure P x₀ T =
      ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).bind (fun t ↦ P t x₀) := rfl

private lemma uniformIoc_ac_Ioi (T : ℝ) :
    ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)) ≪ volume.restrict (Set.Ioi 0) :=
  fun s hs ↦ by
    have hs' : (volume.restrict (Set.Ioc 0 T)) s = 0 :=
      le_antisymm ((Measure.restrict_mono_set volume Ioc_subset_Ioi_self s).trans hs.le) zero_le
    rw [smul_apply, smul_eq_mul, hs', mul_zero]

/-- `semigroupCesaroMeasure P x₀ T` is a probability measure for `T > 0` and Markov `P`. -/
theorem isProbabilityMeasure_semigroupCesaroMeasure [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} {T : ℝ} (hT : 0 < T) (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hmeas : AEMeasurable (fun t ↦ P t x₀) (volume.restrict (Set.Ioi 0))) :
    IsProbabilityMeasure (semigroupCesaroMeasure P x₀ T) := by
  let ν := (ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)
  have : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top⟩
  refine ⟨?_⟩
  rw [semigroupCesaroMeasure_apply,
    Measure.bind_apply MeasurableSet.univ (hmeas.mono_ac (uniformIoc_ac_Ioi T))]
  have hae : (fun t ↦ P t x₀ univ) =ᵐ[ν] fun _ ↦ 1 := by
    have hmem : ∀ᵐ t ∂ν, t ∈ Set.Ioc 0 T := by
      rw [ae_iff]; dsimp only [ν]
      rw [smul_apply, smul_eq_mul, ae_iff.mp (ae_restrict_mem measurableSet_Ioc), mul_zero]
    filter_upwards [hmem] with t ht
    have : IsMarkovKernel (P t) := hP t ht.1; simp
  rw [lintegral_congr_ae hae, lintegral_one, measure_univ]

/-- Bochner expectation formula against `semigroupCesaroMeasure P x₀ T`. -/
theorem integral_semigroupCesaroMeasure [MeasurableSpace S]
    {P : ℝ → Kernel S S} {x₀ : S} {T : ℝ} (hT : 0 < T) (hP : ∀ t > 0, IsMarkovKernel (P t))
    (hmeas : AEMeasurable (fun t ↦ P t x₀) (volume.restrict (Set.Ioi 0)))
    {g : S → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ x, |g x| ≤ M) :
    ∫ y, g y ∂(semigroupCesaroMeasure P x₀ T) =
      T⁻¹ * ∫ t in Set.Ioc 0 T, (∫ y, g y ∂(P t x₀)) := by
  have : IsProbabilityMeasure (semigroupCesaroMeasure P x₀ T) :=
    isProbabilityMeasure_semigroupCesaroMeasure hT hP hmeas
  have hint : Integrable g (semigroupCesaroMeasure P x₀ T) := integrable_of_bdd hg hbdd
  rw [semigroupCesaroMeasure_apply] at hint ⊢
  rw [Measure.integral_bind (hmeas.mono_ac (uniformIoc_ac_Ioi T)) hint,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le, smul_eq_mul]

/-- **Krylov–Bogoliubov Existence Theorem (general sequence)**: tightness of Cesàro time-average
measures along `T n → ∞` implies existence of an invariant probability measure. -/
theorem exists_invariant_of_isTightMeasureSet_cesaro_seq [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {P : ℝ → Kernel S S} (hP : IsFellerSemigroup P) (x₀ : S)
    (hmeas : AEMeasurable (fun t ↦ P t x₀) (volume.restrict (Set.Ioi 0)))
    {T : ℕ → ℝ} (hT_pos : ∀ n, 0 < T n) (hT_tend : Tendsto T atTop atTop)
    (htight : IsTightMeasureSet (Set.range fun n ↦ semigroupCesaroMeasure P x₀ (T n))) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ ∀ t ≥ 0, (P t).Invariant π := by
  let μs : ℕ → ProbabilityMeasure S := fun n ↦ ⟨semigroupCesaroMeasure P x₀ (T n),
    isProbabilityMeasure_semigroupCesaroMeasure (hT_pos n)
      (fun t ht ↦ hP.isMarkovSemigroup.isMarkovKernel ht.le) hmeas⟩
  have htight_pm : IsTightMeasureSet {((μ : ProbabilityMeasure S) : Measure S) |
      μ ∈ Set.range μs} := htight.subset (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩)
  obtain ⟨π_prob, -, hcluster⟩ := (isCompact_closure_of_isTightMeasureSet htight_pm)
    (f := map μs atTop)
    (tendsto_principal.mpr (.of_forall fun n ↦ subset_closure (mem_range_self n)))
  obtain ⟨U, hUle, hUtend⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let π : Measure S := (π_prob : Measure S)
  have : IsProbabilityMeasure π := π_prob.prop
  refine ⟨π, inferInstance, fun r hr ↦ ?_⟩
  have : IsMarkovKernel (P r) := hP.isMarkovSemigroup.isMarkovKernel hr
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  have hg_bdd : ∀ w : S, |g w| ≤ ‖g‖ := fun w ↦ by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm w
  let Pg : BoundedContinuousFunction S ℝ :=
    ⟨⟨fun x ↦ ∫ y, g y ∂(P r x), (hP.isFellerKernel hr).continuous_integral g⟩,
      ⟨2 * ‖g‖, fun x y ↦ by
        rw [Real.dist_eq]; exact (abs_sub _ _).trans
          (by linarith [abs_integral_prob_le g.continuous.measurable hg_bdd (ν := P r x),
            abs_integral_prob_le g.continuous.measurable hg_bdd (ν := P r y)])⟩⟩
  have hint_g : Integrable g ((P r) ∘ₘ π) := integrable_of_bdd g.continuous.measurable hg_bdd
  rw [Measure.comp_eq_comp_const_apply] at hint_g
  have hPg_int : ∫ x, Pg x ∂π = ∫ y, g y ∂((P r) ∘ₘ π) := by
    rw [Measure.comp_eq_comp_const_apply]
    simpa only [Kernel.const_apply, Pg, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
      using (Kernel.integral_comp hint_g).symm
  rw [← hPg_int]
  have hlim := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend) Pg).sub
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend) g)
  refine sub_eq_zero.mp (tendsto_nhds_unique hlim ?_)
  let κ_x₀ : ℝ → Measure S := hmeas.mk (fun t ↦ P t x₀)
  let Φ : ℝ → ℝ := fun t ↦ ∫ y, g y ∂(P t x₀)
  have hΦ_sm : StronglyMeasurable (fun t ↦ ∫ y, g y ∂(κ_x₀ t)) :=
    g.continuous.measurable.stronglyMeasurable.integral_kernel (κ := ⟨κ_x₀, hmeas.measurable_mk⟩)
  have hΦ_ae_Ioi : Φ =ᵐ[volume.restrict (Set.Ioi 0)] fun t ↦ ∫ y, g y ∂(κ_x₀ t) :=
    hmeas.ae_eq_mk.mono fun t ht ↦ by
      have ht' : P t x₀ = κ_x₀ t := ht; dsimp only [Φ]; rw [ht']
  have hΦ_bdd : ∀ t ≥ 0, |Φ t| ≤ ‖g‖ := fun t ht ↦ by
    have : IsMarkovKernel (P t) := hP.isMarkovSemigroup.isMarkovKernel ht
    exact abs_integral_prob_le g.continuous.measurable hg_bdd
  have hΦ_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable Φ volume a b := by
    intro a b ha hab; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_le_of_lt ha ht.1
    exact IntegrableOn.of_bound measure_Ioc_lt_top
      ((hΦ_sm.aestronglyMeasurable.congr hΦ_ae_Ioi.symm).mono_measure
        (Measure.restrict_mono hsub le_rfl)) ‖g‖
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
        (Real.norm_eq_abs _).trans_le (hΦ_bdd t (ha.trans ht.1.le))))
  have hbound : ∀ n : ℕ, |∫ x, Pg x ∂(μs n) - ∫ x, g x ∂(μs n)| ≤ 2 * ‖g‖ * r / T n := fun n ↦ by
    change |∫ x, Pg x ∂(semigroupCesaroMeasure P x₀ (T n)) -
      ∫ x, g x ∂(semigroupCesaroMeasure P x₀ (T n))| ≤ _
    have hg_eq := integral_semigroupCesaroMeasure (hT_pos n)
      (fun t ht ↦ hP.isMarkovSemigroup.isMarkovKernel ht.le) hmeas g.continuous.measurable hg_bdd
    have hPg_eq : ∫ x, Pg x ∂(semigroupCesaroMeasure P x₀ (T n)) =
        (T n)⁻¹ * ∫ t in Set.Ioc 0 (T n), Φ (t + r) := by
      rw [integral_semigroupCesaroMeasure (hT_pos n)
        (fun t ht ↦ hP.isMarkovSemigroup.isMarkovKernel ht.le) hmeas Pg.continuous.measurable
        (fun w ↦ by simpa [Real.norm_eq_abs] using Pg.norm_coe_le_norm w)]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have : IsMarkovKernel (P t) := hP.isMarkovSemigroup.isMarkovKernel ht.1.le
      have : IsMarkovKernel (P (t + r)) :=
        hP.isMarkovSemigroup.isMarkovKernel (add_nonneg ht.1.le hr)
      have hint_tr : Integrable g (P (t + r) x₀) :=
        integrable_of_bdd g.continuous.measurable hg_bdd
      dsimp only [Φ]; rw [hP.isMarkovSemigroup.comp_apply ht.1.le hr x₀] at hint_tr ⊢
      exact (Measure.integral_bind (P r).aemeasurable hint_tr).symm
    rw [hg_eq, hPg_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (hT_pos n))]
    have h_int_diff : (∫ t in Set.Ioc 0 (T n), Φ (t + r)) - ∫ t in Set.Ioc 0 (T n), Φ t =
        (∫ t in T n..(T n + r), Φ t) - ∫ t in (0 : ℝ)..r, Φ t := by
      rw [← intervalIntegral.integral_of_le (hT_pos n).le,
        ← intervalIntegral.integral_of_le (hT_pos n).le,
        intervalIntegral.integral_comp_add_right Φ r, zero_add]
      linarith [intervalIntegral.integral_add_adjacent_intervals
          (hΦ_int le_rfl hr) (hΦ_int hr (le_add_of_nonneg_left (hT_pos n).le)),
        intervalIntegral.integral_add_adjacent_intervals
          (hΦ_int le_rfl (hT_pos n).le) (hΦ_int (hT_pos n).le (le_add_of_nonneg_right hr))]
    have hbd_ivl : ∀ {a : ℝ}, 0 ≤ a → |∫ t in a..(a + r), Φ t| ≤ ‖g‖ * r := fun {a} ha ↦ by
      have hle3 := (intervalIntegral.abs_integral_le_integral_abs
        (le_add_of_nonneg_right hr)).trans (intervalIntegral.integral_mono_on
          (le_add_of_nonneg_right hr) (hΦ_int ha (le_add_of_nonneg_right hr)).abs
          intervalIntegrable_const fun t ht ↦ hΦ_bdd t (ha.trans ht.1))
      rwa [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm] at hle3
    rw [h_int_diff]
    have hbd0 := hbd_ivl (le_refl (0 : ℝ)); rw [zero_add] at hbd0
    have htot : |(∫ t in T n..(T n + r), Φ t) - ∫ t in (0 : ℝ)..r, Φ t| ≤ 2 * ‖g‖ * r :=
      (abs_sub _ _).trans (by linarith [hbd_ivl (hT_pos n).le])
    calc (T n)⁻¹ * |(∫ t in T n..(T n + r), Φ t) - ∫ t in (0 : ℝ)..r, Φ t|
        ≤ (T n)⁻¹ * (2 * ‖g‖ * r) := mul_le_mul_of_nonneg_left htot (inv_pos.mpr (hT_pos n)).le
      _ = 2 * ‖g‖ * r / T n := by ring
  exact squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
    ((tendsto_const_nhds.div_atTop hT_tend).mono_left hUle)

/-- **Krylov–Bogoliubov Existence Theorem**: tightness of
`{semigroupCesaroMeasure P x₀ ((n : ℝ) + 1) | n : ℕ}` implies existence of an invariant
probability measure. -/
theorem exists_invariant_of_isTightMeasureSet_cesaro [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {P : ℝ → Kernel S S} (hP : IsFellerSemigroup P) (x₀ : S)
    (hmeas : AEMeasurable (fun t ↦ P t x₀) (volume.restrict (Set.Ioi 0)))
    (htight : IsTightMeasureSet {semigroupCesaroMeasure P x₀ ((n : ℝ) + 1) | n : ℕ}) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ ∀ t ≥ 0, (P t).Invariant π :=
  exists_invariant_of_isTightMeasureSet_cesaro_seq hP x₀ hmeas (T := fun n : ℕ ↦ (n : ℝ) + 1)
    (fun _ ↦ by positivity) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) htight

end KrylovBogoliubov

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma resetSemigroup_uncurry_measurable {ν : Measure ℝ} :
    ∀ B : Set ℝ, MeasurableSet B →
      Measurable (Function.uncurry fun t x : ℝ ↦ (resetSemigroup ν t x) B) := fun B hB ↦ by
  have heq : (Function.uncurry fun t x : ℝ ↦ (resetSemigroup ν t x) B) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1)) * Measure.dirac p.2 B +
        ENNReal.ofReal (1 - Real.exp (-p.1)) * ν B := funext fun p ↦ by
    simp [Function.uncurry, resetSemigroup_apply, add_apply, smul_apply, smul_eq_mul]
  rw [heq]; exact (((continuous_fst.neg).rexp.measurable.ennreal_ofReal).mul
    ((Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp measurable_snd))).add
    (((continuous_const.sub (continuous_fst.neg).rexp).measurable.ennreal_ofReal).mul
      measurable_const)

private lemma integral_resetSemigroup {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hbdd : ∀ x, |f x| ≤ M) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    ∫ w, f w ∂(resetSemigroup ν t z) =
      Real.exp (-t) * f z + (1 - Real.exp (-t)) * ∫ w, f w ∂ν := by
  have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-t)) • Measure.dirac z) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-t)) • ν) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  rw [resetSemigroup_apply, integral_add_measure (integrable_of_bdd hf hbdd)
      (integrable_of_bdd hf hbdd), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))),
    smul_eq_mul, smul_eq_mul, integral_dirac' _ z hf.stronglyMeasurable]

private lemma resetSemigroup_hasEProperty {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    HasEProperty (resetSemigroup ν) :=
  hasEProperty_of_forall_lipschitz_le fun K f hf ⟨M, hM⟩ t ht x y ↦ by
    rw [integral_resetSemigroup hf.continuous.measurable hM ht y,
      integral_resetSemigroup hf.continuous.measurable hM ht x]
    have hsub : Real.exp (-t) * f y + (1 - Real.exp (-t)) * (∫ w, f w ∂ν) -
        (Real.exp (-t) * f x + (1 - Real.exp (-t)) * (∫ w, f w ∂ν)) =
        Real.exp (-t) * (f y - f x) := by ring
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans
      (by simpa only [Real.dist_eq] using hf.dist_le_mul y x)

private lemma resetSemigroup_isFellerSemigroup {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    IsFellerSemigroup (resetSemigroup ν) := by
  refine ⟨isMarkovSemigroup_resetSemigroup ν, fun t ht ↦ isFellerKernel_iff.mpr fun g ↦ ?_⟩
  have heq : (fun x ↦ ∫ y, g y ∂(resetSemigroup ν t x)) =
      fun x ↦ Real.exp (-t) * g x + (1 - Real.exp (-t)) * ∫ y, g y ∂ν := funext fun x ↦
    integral_resetSemigroup g.continuous.measurable
      (fun w ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm w) ht x
  rw [heq]; exact (continuous_const.mul g.continuous).add continuous_const

/-- **Nontrivial witness for `IsTopologicallyIrreducible`**: on `ℝ` (`[Nontrivial ℝ]`),
`resetSemigroup (gaussianReal 0 1)` is topologically irreducible, whereas
`resetSemigroup (Measure.dirac 0)` fails `IsTopologicallyIrreducible`. -/
theorem exists_nontrivial_isTopologicallyIrreducible_and_not :
    ∃ (P₁ P₂ : ℝ → Kernel ℝ ℝ), Nontrivial ℝ ∧ IsMarkovSemigroup P₁ ∧ IsMarkovSemigroup P₂ ∧
      IsTopologicallyIrreducible P₁ ∧ ¬ IsTopologicallyIrreducible P₂ := by
  refine ⟨resetSemigroup (gaussianReal 0 1), resetSemigroup (Measure.dirac 0), inferInstance,
    isMarkovSemigroup_resetSemigroup _, isMarkovSemigroup_resetSemigroup _, ?_, fun h ↦ ?_⟩
  · intro t ht x B hB hne
    rw [resetSemigroup_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hg : gaussianReal 0 1 B ≠ 0 := fun h0 ↦ (hB.measure_pos volume hne).ne'
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
    exact lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))).ne' hg)
      le_add_self
  · have hpos := h 1 zero_lt_one 0 (Ioo 1 2) isOpen_Ioo ⟨3 / 2, by norm_num⟩
    simp [resetSemigroup_apply, Measure.dirac_apply' _ measurableSet_Ioo] at hpos

/-- **Nontrivial positive witness on `ℝ`**: `resetSemigroup (Measure.dirac 0)` is a Feller Markov
semigroup satisfying `HasEProperty` and `IsAccessibleTo · 0` with unique invariant probability
measure `Measure.dirac 0`. -/
theorem exists_nontrivial_isAccessibleTo_resetSemigroup_real :
    ∃ (P : ℝ → Kernel ℝ ℝ) (π : Measure ℝ), Nontrivial ℝ ∧ IsFellerSemigroup P ∧ HasEProperty P ∧
      IsAccessibleTo P 0 ∧ IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → (∀ t ≥ 0, (P t).Invariant π') → π' = π) := by
  let P := resetSemigroup (Measure.dirac (0 : ℝ))
  have hP_acc : IsAccessibleTo P 0 := isAccessibleTo_of_forall_nhds_exists_Icc_pos
    (fun t ht ↦ (isMarkovSemigroup_resetSemigroup _).isMarkovKernel ht.le) fun x U hU hxU ↦ by
      have hmeas_x : Measurable (fun t ↦ P t x) :=
        (Measure.measurable_of_measurable_coe _ resetSemigroup_uncurry_measurable).comp
          (measurable_id.prodMk measurable_const)
      refine ⟨((Measure.measurable_coe hU.measurableSet).comp
        hmeas_x).ennreal_toReal.aestronglyMeasurable, 1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have : IsMarkovKernel (P t) := (isMarkovSemigroup_resetSemigroup _).isMarkovKernel ht0.le
      rw [Measure.real, ENNReal.toReal_pos_iff]; refine ⟨?_, measure_lt_top _ _⟩
      rw [resetSemigroup_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply_of_mem hxU, mul_one]
      exact lt_of_lt_of_le
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))) le_add_self
  exact ⟨P, Measure.dirac 0, inferInstance, resetSemigroup_isFellerSemigroup,
    resetSemigroup_hasEProperty, hP_acc, inferInstance,
    fun t ht ↦ invariant_resetSemigroup (Measure.dirac 0) ht, fun π' _ hπ' ↦
      eq_of_hasEProperty_of_isAccessibleTo (isMarkovSemigroup_resetSemigroup _)
        resetSemigroup_uncurry_measurable resetSemigroup_hasEProperty ⟨0, hP_acc⟩ hπ'
        (fun t ht ↦ invariant_resetSemigroup (Measure.dirac 0) ht)⟩

/-- **Nontrivial negative witness on `ℝ` (sharpness of accessibility)**: `fun _ ↦ Kernel.id`
satisfies `IsFellerSemigroup` and `HasEProperty`, fails `IsAccessibleTo · 0`, and admits distinct
invariant probability measures `Measure.dirac 0 ≠ Measure.dirac 1`. -/
theorem exists_nontrivial_hasEProperty_not_isAccessibleTo_const_id_real :
    ∃ (P : ℝ → Kernel ℝ ℝ) (μ₁ μ₂ : Measure ℝ), Nontrivial ℝ ∧ IsFellerSemigroup P ∧
      HasEProperty P ∧ ¬ IsAccessibleTo P 0 ∧ IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      (∀ t ≥ 0, (P t).Invariant μ₁) ∧ (∀ t ≥ 0, (P t).Invariant μ₂) ∧ μ₁ ≠ μ₂ := by
  let P : ℝ → Kernel ℝ ℝ := fun _ ↦ Kernel.id
  refine ⟨P, Measure.dirac 0, Measure.dirac 1, inferInstance,
    ⟨isMarkovSemigroup_const_id, fun _ _ ↦ isFellerKernel_iff.mpr fun g ↦ by
      simpa [P, Kernel.id_apply, integral_dirac' _ _ g.continuous.measurable.stronglyMeasurable]
        using g.continuous⟩,
    hasEProperty_of_forall_lipschitz_le fun K f hf _ _ _ x y ↦ by
      simp only [P, Kernel.id_apply,
        integral_dirac' _ _ hf.continuous.measurable.stronglyMeasurable]
      simpa [Real.dist_eq] using hf.dist_le_mul y x,
    fun h ↦ ?_, inferInstance, inferInstance,
    fun _ _ ↦ Measure.id_comp, fun _ _ ↦ Measure.id_comp, fun h ↦ by
      have h0 := congrArg (fun m : Measure ℝ ↦ m {0}) h; simp at h0⟩
  have hpos := h.resolventProb_pos 1 isOpen_Ioo (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num) zero_lt_one
  have hzero : resolventProb P 1 1 (Ioo (-1 : ℝ) 1) = 0 := by
    simp [P, resolventProb_apply, Kernel.id_apply, Measure.real,
      Measure.dirac_apply' _ measurableSet_Ioo]
  linarith

/-- **Non-tautology witness for `HasEProperty` and `IsFellerSemigroup`**: on `ℝ` (`[Nontrivial ℝ]`),
the threshold-reset semigroup fixing `0` and resetting `x ≠ 0` to `1` is a `IsMarkovSemigroup`
that fails both `HasEProperty` and `IsFellerSemigroup`. -/
theorem exists_nontrivial_not_hasEProperty_and_not_isFellerSemigroup_real :
    ∃ (P : ℝ → Kernel ℝ ℝ),
      Nontrivial ℝ ∧ IsMarkovSemigroup P ∧ ¬ HasEProperty P ∧ ¬ IsFellerSemigroup P := by
  classical
  let Q := resetSemigroup (Measure.dirac (1 : ℝ))
  let hQ_ms := isMarkovSemigroup_resetSemigroup (Measure.dirac (1 : ℝ))
  let P : ℝ → Kernel ℝ ℝ := fun t ↦
    { toFun := fun x ↦ if x = 0 then Measure.dirac 0 else Q t x
      measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
        have heq : (fun x : ℝ ↦ (if x = 0 then Measure.dirac 0 else Q t x) B) =
            fun x ↦ if x = 0 then Measure.dirac 0 B else Q t x B :=
          funext fun x ↦ by split_ifs <;> rfl
        rw [heq]; exact Measurable.ite (measurableSet_singleton 0) measurable_const
          ((Q t).measurable_coe hB) }
  have hP_apply : ∀ t x, P t x = if x = 0 then Measure.dirac 0 else Q t x := fun _ _ ↦ rfl
  have hP_ms : IsMarkovSemigroup P := by
    refine ⟨fun t ht ↦ ⟨fun x ↦ ?_⟩, ?_, fun s hs t ht ↦ ?_⟩
    · rw [hP_apply]; split_ifs
      · infer_instance
      · exact (hQ_ms.isMarkovKernel ht).isProbabilityMeasure x
    · ext x B hB; rw [hP_apply]; split_ifs with hx <;>
        simp [hx, Q, hQ_ms.zero_eq_id, Kernel.id_apply]
    · ext x B hB; rw [Kernel.comp_apply' _ _ _ hB, hP_apply, hP_apply]; split_ifs with hx
      · simp [hP_apply]
      · have hsupp : Q s x {y : ℝ | ¬ y ≠ 0} = 0 := by
          have hset : {y : ℝ | ¬ y ≠ 0} = {0} := by ext y; simp
          rw [hset]; dsimp only [Q]
          rw [resetSemigroup_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
            Measure.dirac_apply, Measure.dirac_apply,
            indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx),
            indicator_of_notMem (by norm_num)]; simp
        have h1 : (∫⁻ y, P t y B ∂Q s x) = ∫⁻ y, Q t y B ∂Q s x := by
          refine lintegral_congr_ae ?_; filter_upwards [ae_iff.mpr hsupp] with y hy
          rw [hP_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy]
        rw [h1, ← Kernel.comp_apply' (Q t) (Q s) x hB, ← hQ_ms.add_eq_comp hs ht]
  let φ : ℝ → ℝ := fun z ↦ max 0 (min 1 z)
  have hφ_lip : LipschitzWith 1 φ := (LipschitzWith.id.const_min 1).const_max 0
  have hφ_bdd : ∀ z, |φ z| ≤ 1 := fun z ↦
    abs_le.mpr ⟨by linarith [le_max_left 0 (min 1 z)], max_le zero_le_one (min_le_left _ _)⟩
  have hP0 : ∫ z, φ z ∂(P 1 0) = 0 := by
    rw [hP_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      integral_dirac' _ 0 hφ_lip.continuous.measurable.stronglyMeasurable]; norm_num [φ]
  have hPy : ∀ y : ℝ, y ≠ 0 → 1 - Real.exp (-1) ≤ ∫ z, φ z ∂(P 1 y) := fun y hy ↦ by
    rw [hP_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy,
      show Q 1 y = resetSemigroup (Measure.dirac 1) 1 y from rfl,
      integral_resetSemigroup hφ_lip.continuous.measurable hφ_bdd zero_le_one y,
      integral_dirac' _ 1 hφ_lip.continuous.measurable.stronglyMeasurable]
    have hφ1 : φ 1 = 1 := by norm_num [φ]
    rw [hφ1, mul_one]; nlinarith [le_max_left (0 : ℝ) (min 1 y), (Real.exp_pos (-1 : ℝ)).le]
  have hc : 1 / 2 < 1 - Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg]; linarith [inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2) |>.mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)]
  refine ⟨P, inferInstance, hP_ms, fun hE ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨δ, hδ, hlip⟩ := hE 1 φ hφ_lip ⟨1, hφ_bdd⟩ 0 (1 / 2) (by norm_num)
    let y := min (δ / 2) 1
    have hy0 : y ≠ 0 := (lt_min (half_pos hδ) zero_lt_one).ne'
    have hyd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) zero_lt_one)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hbd := hlip y hyd 1 zero_le_one
    rw [hP0, sub_zero,
      abs_of_nonneg ((by linarith : (0 : ℝ) ≤ 1 - Real.exp (-1)).trans (hPy y hy0))] at hbd
    linarith [hPy y hy0]
  · let φ_bcf : BoundedContinuousFunction ℝ ℝ :=
      ⟨⟨φ, hφ_lip.continuous⟩, ⟨2, fun a b ↦ by
        rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hφ_bdd a, hφ_bdd b])⟩⟩
    have hlim_int := (((hF.isFellerKernel zero_le_one).continuous_integral φ_bcf).tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (fun n : ℕ ↦ ∫ z, φ z ∂(P 1 ((1 : ℝ) / ((n : ℝ) + 1)))) atTop
      (𝓝 (∫ z, φ z ∂(P 1 0))) at hlim_int
    rw [hP0] at hlim_int
    linarith [ge_of_tendsto hlim_int
      (Eventually.of_forall fun n : ℕ ↦ hPy _ (one_div_ne_zero (by positivity)))]

end Witnesses

end ProbabilityTheory
