module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Shift

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Dynamics.Ergodic.Extreme
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Ergodic Theory of Stationary Markov Chains

Ergodic theory of canonical homogeneous Markov path measures `markovChainLaw ν κ` on arbitrary
measurable state spaces $(E, \mathcal{E})$, counting-measure irreducible strong laws, and periodic
ergodicity-versus-mixing separation on `(Bool, uniformBoolMeasure)`.

## Main declarations

* `ProbabilityTheory.Kernel.IsAEHarmonic`, `ProbabilityTheory.Kernel.IsAEAbsorbing`,
  `ProbabilityTheory.Kernel.pathEventProb`, `ProbabilityTheory.swapBoolKernel`.
* `ProbabilityTheory.Kernel.Invariant.ergodic_shift_markovChainLaw_tfae`,
  `ProbabilityTheory.Kernel.Invariant.ergodic_markovChainLaw_of_isIrreducible`,
  `ProbabilityTheory.Kernel.Invariant.eq_of_isIrreducible`,
  `ProbabilityTheory.Kernel.Invariant.ae_tendsto_cesaro_of_isIrreducible`,
  `ProbabilityTheory.Kernel.Invariant.tendsto_integral_abs_cesaro_of_isIrreducible`.

## References

* Saikat Sengupta, Koulik Khamaru, Suvrojit Ghosh, Tirthankar Dasgupta, *Design Stability in
  Adaptive Experiments: Implications for Treatment Effect Estimation*, arXiv:2510.22351 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory.Kernel
/-! ### 1. Harmonic observables and almost-absorbing events -/

section HarmonicAndAbsorbing
variable {E : Type*} [MeasurableSpace E]

/-- A real observable `h : E → ℝ` is `ν`-*almost everywhere `κ`-harmonic* if `h` is measurable,
`κ x`-integrable for `ν`-a.e. `x`, and `∫ y, h y ∂(κ x) = h x` for `ν`-a.e. `x`. -/
def IsAEHarmonic (κ : Kernel E E) (ν : Measure E) (h : E → ℝ) : Prop :=
  Measurable h ∧ (∀ᵐ x ∂ν, Integrable h (κ x)) ∧ ∀ᵐ x ∂ν, ∫ y, h y ∂(κ x) = h x

/-- Definitional expansion of `Kernel.IsAEHarmonic`. -/
lemma isAEHarmonic_def (κ : Kernel E E) (ν : Measure E) (h : E → ℝ) : κ.IsAEHarmonic ν h =
    (Measurable h ∧ (∀ᵐ x ∂ν, Integrable h (κ x)) ∧ ∀ᵐ x ∂ν, ∫ y, h y ∂(κ x) = h x) := by rfl

/-- Characterization of `Kernel.IsAEHarmonic` by measurability, a.e. integrability, and a.e.
mean-value invariance. -/
@[simp, grind =] lemma isAEHarmonic_iff {κ : Kernel E E} {ν : Measure E} {h : E → ℝ} :
    κ.IsAEHarmonic ν h ↔
      Measurable h ∧ (∀ᵐ x ∂ν, Integrable h (κ x)) ∧ ∀ᵐ x ∂ν, ∫ y, h y ∂(κ x) = h x := by rfl

/-- Measurability projection of `Kernel.IsAEHarmonic`. -/
lemma IsAEHarmonic.measurable {κ : Kernel E E} {ν : Measure E} {h : E → ℝ}
    (hh : κ.IsAEHarmonic ν h) : Measurable h := hh.1

/-- Almost-everywhere kernel-integrability projection of `Kernel.IsAEHarmonic`. -/
lemma IsAEHarmonic.ae_integrable {κ : Kernel E E} {ν : Measure E} {h : E → ℝ}
    (hh : κ.IsAEHarmonic ν h) : ∀ᵐ x ∂ν, Integrable h (κ x) := hh.2.1

/-- Almost-everywhere harmonicity projection of `Kernel.IsAEHarmonic`. -/
lemma IsAEHarmonic.ae_integral_eq {κ : Kernel E E} {ν : Measure E} {h : E → ℝ}
    (hh : κ.IsAEHarmonic ν h) : ∀ᵐ x ∂ν, ∫ y, h y ∂(κ x) = h x := hh.2.2

/-- Pointwise constructor for `IsAEHarmonic` from everywhere integrability and harmonicity. -/
theorem IsAEHarmonic.of_forall {κ : Kernel E E} (ν : Measure E) {h : E → ℝ} (hmeas : Measurable h)
    (hint : ∀ x, Integrable h (κ x)) (heq : ∀ x, ∫ y, h y ∂(κ x) = h x) : κ.IsAEHarmonic ν h :=
  ⟨hmeas, Eventually.of_forall hint, Eventually.of_forall heq⟩

/-- The zero observable is `ν`-almost-everywhere `κ`-harmonic. -/
theorem isAEHarmonic_zero (κ : Kernel E E) (ν : Measure E) : κ.IsAEHarmonic ν 0 :=
  IsAEHarmonic.of_forall ν measurable_zero (fun x ↦ integrable_zero _ _ (κ x))
    fun _ ↦ integral_zero E ℝ

/-- Every constant observable is `ν`-a.e. `κ`-harmonic for a Markov kernel `κ`. -/
theorem isAEHarmonic_const (κ : Kernel E E) [IsMarkovKernel κ] (ν : Measure E) (c : ℝ) :
    κ.IsAEHarmonic ν (Function.const E c) :=
  IsAEHarmonic.of_forall ν measurable_const (fun x ↦ integrable_const c) fun x ↦ by
    simp [probReal_univ]

/-- Closure of `IsAEHarmonic` under pointwise addition. -/
theorem IsAEHarmonic.add {κ : Kernel E E} {ν : Measure E} {h₁ h₂ : E → ℝ}
    (hh₁ : κ.IsAEHarmonic ν h₁) (hh₂ : κ.IsAEHarmonic ν h₂) : κ.IsAEHarmonic ν (h₁ + h₂) := by
  refine ⟨hh₁.measurable.add hh₂.measurable, ?_, ?_⟩
  · filter_upwards [hh₁.ae_integrable, hh₂.ae_integrable] with x hi₁ hi₂ using hi₁.add hi₂
  · filter_upwards [hh₁.ae_integrable, hh₂.ae_integrable, hh₁.ae_integral_eq,
      hh₂.ae_integral_eq] with x hi₁ hi₂ he₁ he₂
    simp only [Pi.add_apply]; rw [integral_add hi₁ hi₂, he₁, he₂]

/-- Closure of `IsAEHarmonic` under negation. -/
theorem IsAEHarmonic.neg {κ : Kernel E E} {ν : Measure E} {h : E → ℝ}
    (hh : κ.IsAEHarmonic ν h) : κ.IsAEHarmonic ν (-h) :=
  ⟨hh.measurable.neg, hh.ae_integrable.mono fun x hi ↦ hi.neg,
    hh.ae_integral_eq.mono fun x he ↦ by simp only [Pi.neg_apply, integral_neg, he]⟩

/-- Closure of `IsAEHarmonic` under pointwise subtraction. -/
theorem IsAEHarmonic.sub {κ : Kernel E E} {ν : Measure E} {h₁ h₂ : E → ℝ}
    (hh₁ : κ.IsAEHarmonic ν h₁) (hh₂ : κ.IsAEHarmonic ν h₂) : κ.IsAEHarmonic ν (h₁ - h₂) := by
  simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg

/-- Closure of `IsAEHarmonic` under scalar multiplication. -/
theorem IsAEHarmonic.smul {κ : Kernel E E} {ν : Measure E} {h : E → ℝ} (c : ℝ)
    (hh : κ.IsAEHarmonic ν h) : κ.IsAEHarmonic ν (c • h) :=
  ⟨hh.measurable.const_smul c, hh.ae_integrable.mono fun x hi ↦ hi.smul c,
    hh.ae_integral_eq.mono fun x he ↦ by simp [integral_const_mul, he]⟩

/-- Closure of `IsAEHarmonic` under left constant multiplication. -/
theorem IsAEHarmonic.const_mul {κ : Kernel E E} {ν : Measure E} {h : E → ℝ} (c : ℝ)
    (hh : κ.IsAEHarmonic ν h) : κ.IsAEHarmonic ν (fun x ↦ c * h x) := hh.smul c

/-- Under `κ.Invariant ν`, `IsAEHarmonic` transfers across `ν`-a.e. equal measurable observables. -/
theorem IsAEHarmonic.congr_ae {κ : Kernel E E} {ν : Measure E} (hν : κ.Invariant ν)
    {h₁ h₂ : E → ℝ} (hh₁ : κ.IsAEHarmonic ν h₁) (hm₂ : Measurable h₂) (heq : h₁ =ᵐ[ν] h₂) :
    κ.IsAEHarmonic ν h₂ := by
  have hN : MeasurableSet {y : E | h₁ y ≠ h₂ y} := (measurableSet_eq_fun hh₁.measurable hm₂).compl
  have hbind : ∫⁻ x, κ x {y : E | h₁ y ≠ h₂ y} ∂ν = 0 := by
    rw [← Measure.bind_apply hN κ.aemeasurable, hν.def]; exact heq
  have hκ_eq : ∀ᵐ x ∂ν, h₁ =ᵐ[κ x] h₂ := (lintegral_eq_zero_iff (κ.measurable_coe hN)).mp hbind
  refine ⟨hm₂, ?_, ?_⟩
  · filter_upwards [hh₁.ae_integrable, hκ_eq] with x hi hx_eq using hi.congr hx_eq
  · filter_upwards [hh₁.ae_integral_eq, heq, hκ_eq] with x hint hx hx_eq
    rw [← integral_congr_ae hx_eq, hint, hx]

/-- Symmetric `ν`-a.e. congruence of `IsAEHarmonic` under a `κ`-invariant measure `ν`. -/
theorem Invariant.isAEHarmonic_congr_ae {κ : Kernel E E} {ν : Measure E} (hν : κ.Invariant ν)
    {h₁ h₂ : E → ℝ} (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) (heq : h₁ =ᵐ[ν] h₂) :
    κ.IsAEHarmonic ν h₁ ↔ κ.IsAEHarmonic ν h₂ :=
  ⟨fun hh₁ ↦ hh₁.congr_ae hν hm₂ heq, fun hh₂ ↦ hh₂.congr_ae hν hm₁ heq.symm⟩

/-- A measurable set `B ⊆ E` is `ν`-*almost absorbing* for `κ` if
`κ x B = B.indicator 1 x` for `ν`-almost every `x : E`. -/
def IsAEAbsorbing (κ : Kernel E E) (ν : Measure E) (B : Set E) : Prop :=
  MeasurableSet B ∧ ∀ᵐ x ∂ν, κ x B = B.indicator (1 : E → ℝ≥0∞) x

/-- Definitional expansion of `Kernel.IsAEAbsorbing`. -/
lemma isAEAbsorbing_def (κ : Kernel E E) (ν : Measure E) (B : Set E) : κ.IsAEAbsorbing ν B =
    (MeasurableSet B ∧ ∀ᵐ x ∂ν, κ x B = B.indicator (1 : E → ℝ≥0∞) x) := by rfl

/-- Characterization of `Kernel.IsAEAbsorbing` by measurability and a.e. indicator transition
probability. -/
@[simp, grind =] lemma isAEAbsorbing_iff {κ : Kernel E E} {ν : Measure E} {B : Set E} :
    κ.IsAEAbsorbing ν B ↔
      MeasurableSet B ∧ ∀ᵐ x ∂ν, κ x B = B.indicator (1 : E → ℝ≥0∞) x := by rfl

/-- Measurability projection of `Kernel.IsAEAbsorbing`. -/
lemma IsAEAbsorbing.measurableSet {κ : Kernel E E} {ν : Measure E} {B : Set E}
    (hB : κ.IsAEAbsorbing ν B) : MeasurableSet B := hB.1

/-- Almost-everywhere transition-probability identity for `Kernel.IsAEAbsorbing`. -/
lemma IsAEAbsorbing.ae_apply_eq_indicator {κ : Kernel E E} {ν : Measure E} {B : Set E}
    (hB : κ.IsAEAbsorbing ν B) : ∀ᵐ x ∂ν, κ x B = B.indicator (1 : E → ℝ≥0∞) x := hB.2

/-- The empty set is `ν`-almost absorbing for every kernel and measure. -/
theorem isAEAbsorbing_empty (κ : Kernel E E) (ν : Measure E) : κ.IsAEAbsorbing ν ∅ :=
  ⟨MeasurableSet.empty, Eventually.of_forall fun x ↦ by simp⟩

/-- Two-sided piecewise characterization of `IsAEAbsorbing` in `ℝ≥0∞`. -/
theorem isAEAbsorbing_iff_ae_mem_and_notMem {κ : Kernel E E} {ν : Measure E} {B : Set E} :
    κ.IsAEAbsorbing ν B ↔
      MeasurableSet B ∧ (∀ᵐ x ∂ν, x ∈ B → κ x B = 1) ∧ (∀ᵐ x ∂ν, x ∉ B → κ x B = 0) := by
  rw [isAEAbsorbing_iff]
  refine and_congr_right' ⟨fun hae ↦ ⟨?_, ?_⟩, fun ⟨hmem, hnot⟩ ↦ ?_⟩
  · filter_upwards [hae] with x hx hBx using by simpa [hBx] using hx
  · filter_upwards [hae] with x hx hBx using by simpa [hBx] using hx
  · filter_upwards [hmem, hnot] with x hx₁ hx₂; by_cases hBx : x ∈ B <;> simp [hBx, hx₁, hx₂]

/-- **One-sided absorption implies two-sided absorption** under a finite `κ`-invariant measure. -/
theorem Invariant.isAEAbsorbing_of_ae_mem {κ : Kernel E E} {ν : Measure E} [IsFiniteMeasure ν]
    (hν : κ.Invariant ν) {B : Set E} (hB : MeasurableSet B) (hmem : ∀ᵐ x ∂ν, x ∈ B → κ x B = 1) :
    κ.IsAEAbsorbing ν B := by
  refine isAEAbsorbing_iff_ae_mem_and_notMem.mpr ⟨hB, hmem, ?_⟩
  have hinv_B : ∫⁻ x, κ x B ∂ν = ν B := by rw [← Measure.bind_apply hB κ.aemeasurable, hν.def]
  have hon_B : ∫⁻ x in B, κ x B ∂ν = ν B := by
    rw [setLIntegral_congr_fun_ae hB (by filter_upwards [hmem] with x hx hBx using hx hBx),
      setLIntegral_one]
  have hsplit : ∫⁻ x in Bᶜ, κ x B ∂ν + ν B = 0 + ν B := by
    rw [zero_add]; nth_rw 1 [← hon_B]; rw [add_comm, lintegral_add_compl _ hB, hinv_B]
  filter_upwards [(setLIntegral_eq_zero_iff hB.compl (κ.measurable_coe hB)).mp
    ((ENNReal.add_left_inj (measure_ne_top ν B)).mp hsplit)] with x hx hnotMem using hx hnotMem

/-- One-sided absorption equivalence under a finite `κ`-invariant measure `ν`. -/
theorem Invariant.isAEAbsorbing_iff_ae_mem {κ : Kernel E E} {ν : Measure E} [IsFiniteMeasure ν]
    (hν : κ.Invariant ν) {B : Set E} :
    κ.IsAEAbsorbing ν B ↔ MeasurableSet B ∧ ∀ᵐ x ∂ν, x ∈ B → κ x B = 1 :=
  ⟨fun h ↦ ⟨h.measurableSet, (isAEAbsorbing_iff_ae_mem_and_notMem.mp h).2.1⟩,
    fun ⟨hB, hmem⟩ ↦ hν.isAEAbsorbing_of_ae_mem hB hmem⟩
end HarmonicAndAbsorbing
section MarkovAbsorbing
variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} [IsMarkovKernel κ] {ν : Measure E}

/-- Real-measure characterization of `IsAEAbsorbing` for a Markov kernel `κ`. -/
theorem isAEAbsorbing_iff_ae_measureReal_eq {B : Set E} :
    κ.IsAEAbsorbing ν B ↔ MeasurableSet B ∧ ∀ᵐ x ∂ν, (κ x).real B = B.indicator (1 : E → ℝ) x := by
  rw [isAEAbsorbing_iff]
  refine and_congr_right' (eventually_congr (Eventually.of_forall fun x ↦ ?_))
  by_cases hx : x ∈ B
  · simp [measureReal_def, hx, ENNReal.toReal_eq_one_iff]
  · simp [measureReal_def, hx, ENNReal.toReal_eq_zero_iff, measure_ne_top (κ x) B]

/-- Almost-everywhere real-valued transition-probability identity for `Kernel.IsAEAbsorbing`. -/
lemma IsAEAbsorbing.ae_measureReal_eq {B : Set E} (hB : κ.IsAEAbsorbing ν B) :
    ∀ᵐ x ∂ν, (κ x).real B = B.indicator (1 : E → ℝ) x :=
  (isAEAbsorbing_iff_ae_measureReal_eq.mp hB).2

/-- Equivalence between `IsAEAbsorbing` of `B` and `IsAEHarmonic` of `B.indicator 1` for a Markov
kernel `κ`. -/
theorem isAEAbsorbing_iff_isAEHarmonic_indicator {B : Set E} :
    κ.IsAEAbsorbing ν B ↔ MeasurableSet B ∧ κ.IsAEHarmonic ν (B.indicator 1) := by
  rw [isAEAbsorbing_iff_ae_measureReal_eq]
  refine and_congr_right fun hB ↦ ⟨fun hae ↦ ⟨measurable_const.indicator hB,
      Eventually.of_forall fun x ↦ (integrable_const (1 : ℝ)).indicator hB, ?_⟩, fun h ↦ ?_⟩
  · filter_upwards [hae] with x hx using (integral_indicator_one hB).trans hx
  · filter_upwards [h.ae_integral_eq] with x hx using (integral_indicator_one hB).symm.trans hx

/-- `Set.univ` is `ν`-almost absorbing for every Markov kernel `κ`. -/
theorem isAEAbsorbing_univ : κ.IsAEAbsorbing ν Set.univ :=
  ⟨MeasurableSet.univ, Eventually.of_forall fun x ↦ by simp⟩

/-- Closure of `IsAEAbsorbing` under complementation for a Markov kernel. -/
theorem IsAEAbsorbing.compl {B : Set E} (hB : κ.IsAEAbsorbing ν B) : κ.IsAEAbsorbing ν Bᶜ := by
  obtain ⟨hm, hmem, hnot⟩ := isAEAbsorbing_iff_ae_mem_and_notMem.mp hB
  refine isAEAbsorbing_iff_ae_mem_and_notMem.mpr ⟨hm.compl, ?_, ?_⟩
  · filter_upwards [hnot] with x hx hxc using (prob_compl_eq_one_iff hm).mpr (hx hxc)
  · filter_upwards [hmem] with x hx hxc using (prob_compl_eq_zero_iff hm).mpr (hx (not_not.mp hxc))

/-- Complement invariance of `IsAEAbsorbing` for a Markov kernel. -/
theorem isAEAbsorbing_compl_iff {B : Set E} : κ.IsAEAbsorbing ν Bᶜ ↔ κ.IsAEAbsorbing ν B :=
  ⟨fun h ↦ compl_compl B ▸ h.compl, IsAEAbsorbing.compl⟩

/-- Restricting a `κ`-invariant measure `ν` to a `ν`-almost-absorbing set `B` is `κ`-invariant. -/
theorem Invariant.restrict_of_isAEAbsorbing (hν : κ.Invariant ν) {B : Set E}
    (hB : κ.IsAEAbsorbing ν B) : κ.Invariant (ν.restrict B) := by
  obtain ⟨hm, hmem, hnot⟩ := isAEAbsorbing_iff_ae_mem_and_notMem.mp hB
  ext A hA
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.restrict_apply hA]
  have hon_B : ∫⁻ x in B, κ x A ∂ν = ∫⁻ x in B, κ x (A ∩ B) ∂ν := by
    refine setLIntegral_congr_fun_ae hm ?_
    filter_upwards [hmem] with x hx hBx
    have hdiff : κ x (A \ B) = 0 :=
      measure_mono_null (fun y hy ↦ hy.2) ((prob_compl_eq_zero_iff hm).mpr (hx hBx))
    rw [← measure_inter_add_sdiff A hm, hdiff, add_zero]
  have hoff_B : ∫⁻ x in Bᶜ, κ x (A ∩ B) ∂ν = 0 :=
    (setLIntegral_eq_zero_iff hm.compl (κ.measurable_coe (hA.inter hm))).mpr
      (by filter_upwards [hnot] with x hx hBx using measure_mono_null inter_subset_right (hx hBx))
  calc
    ∫⁻ x in B, κ x A ∂ν
        = ∫⁻ x in B, κ x (A ∩ B) ∂ν + ∫⁻ x in Bᶜ, κ x (A ∩ B) ∂ν := by rw [hon_B, hoff_B, add_zero]
    _ = (κ ∘ₘ ν) (A ∩ B) := (lintegral_add_compl _ hm).trans
          (Measure.bind_apply (hA.inter hm) κ.aemeasurable).symm
    _ = ν (A ∩ B) := by rw [hν.def]
end MarkovAbsorbing
/-! ### 2. Shift-invariant path events and harmonic hitting probabilities -/

section PathEventProb
variable {E : Type*} [MeasurableSpace E]

/-- Probability `(markovChainLaw (Measure.dirac x) κ).real S` of `S` starting from `x`. -/
noncomputable def pathEventProb (κ : Kernel E E) [IsMarkovKernel κ] (S : Set (ℕ → E)) (x : E) :
    ℝ := (markovChainLaw (Measure.dirac x) κ).real S

/-- Definitional expansion of `Kernel.pathEventProb`. -/
lemma pathEventProb_def (κ : Kernel E E) [IsMarkovKernel κ] (S : Set (ℕ → E)) :
    κ.pathEventProb S = fun x ↦ (markovChainLaw (Measure.dirac x) κ).real S := by rfl

/-- Pointwise evaluation of `Kernel.pathEventProb`. -/
@[simp, grind =] lemma pathEventProb_apply (κ : Kernel E E) [IsMarkovKernel κ]
    (S : Set (ℕ → E)) (x : E) :
    κ.pathEventProb S x = (markovChainLaw (Measure.dirac x) κ).real S := by rfl

variable (κ : Kernel E E) [IsMarkovKernel κ]

/-- For any measurable path event `S`, `x ↦ κ.pathEventProb S x` is measurable. -/
theorem measurable_pathEventProb {S : Set (ℕ → E)} (hS : MeasurableSet S) :
    Measurable (κ.pathEventProb S) := by
  have heq : κ.pathEventProb S = fun x ↦ (κ.markovChainKernel x S).toReal := by
    ext x; simp [measureReal_def]
  exact heq ▸ (κ.markovChainKernel.measurable_coe hS).ennreal_toReal

/-- `κ.pathEventProb S` is everywhere nonnegative. -/
theorem pathEventProb_nonneg (S : Set (ℕ → E)) (x : E) : 0 ≤ κ.pathEventProb S x :=
  pathEventProb_apply κ S x ▸ measureReal_nonneg

/-- `κ.pathEventProb S` is everywhere bounded above by `1`. -/
theorem pathEventProb_le_one (S : Set (ℕ → E)) (x : E) : κ.pathEventProb S x ≤ 1 :=
  pathEventProb_apply κ S x ▸ (measureReal_mono (subset_univ S)).trans_eq probReal_univ

/-- `κ.pathEventProb S` takes values in `[0, 1]` at every state `x : E`. -/
theorem pathEventProb_mem_Icc (S : Set (ℕ → E)) (x : E) :
    0 ≤ κ.pathEventProb S x ∧ κ.pathEventProb S x ≤ 1 :=
  ⟨κ.pathEventProb_nonneg S x, κ.pathEventProb_le_one S x⟩

/-- For any measurable path event `S` and finite measure `μ`, `κ.pathEventProb S` is
`μ`-integrable. -/
theorem integrable_pathEventProb (μ : Measure E) [IsFiniteMeasure μ] {S : Set (ℕ → E)}
    (hS : MeasurableSet S) : Integrable (κ.pathEventProb S) μ :=
  Integrable.of_bound (κ.measurable_pathEventProb hS).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (κ.pathEventProb_nonneg S x)]
      exact κ.pathEventProb_le_one S x)

/-- Integrating `κ.pathEventProb S` against a finite measure `μ` gives
`(markovChainLaw μ κ).real S`. -/
theorem integral_pathEventProb (μ : Measure E) [IsFiniteMeasure μ] {S : Set (ℕ → E)}
    (hS : MeasurableSet S) : ∫ x, κ.pathEventProb S x ∂μ = (markovChainLaw μ κ).real S := by
  have hofReal : ENNReal.ofReal (∫ x, κ.pathEventProb S x ∂μ) = markovChainLaw μ κ S := by
    rw [ofReal_integral_eq_lintegral_ofReal (κ.integrable_pathEventProb μ hS)
        (Eventually.of_forall (κ.pathEventProb_nonneg S)),
      Measure.markovChainLaw_eq_comp, Measure.bind_apply hS κ.markovChainKernel.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [pathEventProb_apply, measureReal_def, ← Kernel.markovChainKernel_apply,
      ENNReal.ofReal_toReal (measure_ne_top _ S)]
  rw [measureReal_def, ← hofReal,
    ENNReal.toReal_ofReal (integral_nonneg (κ.pathEventProb_nonneg S))]

/-- **Everywhere harmonicity** of `κ.pathEventProb S` for measurable shift-invariant `S`. -/
theorem integral_kernel_pathEventProb_eq {S : Set (ℕ → E)} (hS : MeasurableSet S)
    (hinv : shift E ⁻¹' S = S) (x : E) :
    ∫ y, κ.pathEventProb S y ∂(κ x) = κ.pathEventProb S x := by
  rw [κ.integral_pathEventProb (κ x) hS]
  have hshift := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
  simp only [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] at hshift
  rw [← hshift, measureReal_def, Measure.map_apply measurable_shift hS, hinv, ← measureReal_def,
    pathEventProb_apply]

/-- For measurable shift-invariant `S`, `κ.pathEventProb S` is `ν`-a.e. `κ`-harmonic. -/
theorem isAEHarmonic_pathEventProb (ν : Measure E) {S : Set (ℕ → E)} (hS : MeasurableSet S)
    (hinv : shift E ⁻¹' S = S) : κ.IsAEHarmonic ν (κ.pathEventProb S) :=
  IsAEHarmonic.of_forall ν (κ.measurable_pathEventProb hS)
    (fun x ↦ κ.integrable_pathEventProb (κ x) hS) (κ.integral_kernel_pathEventProb_eq hS hinv)
end PathEventProb
section ShiftInvariantCollapse
variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} [IsMarkovKernel κ]
  {ν : Measure E} [IsFiniteMeasure ν]

private lemma tendsto_integral_abs_pathEventProb_sub_indicator {S : Set (ℕ → E)}
    (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |κ.pathEventProb S (ω n) - S.indicator (1 : (ℕ → E) → ℝ) ω|
      ∂markovChainLaw ν κ) atTop (𝓝 0) := by
  let P := markovChainLaw ν κ
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ E)
  let g : (ℕ → E) → ℝ := S.indicator 1
  have hsup : (⨆ n : ℕ, ℱ n) = (inferInstance : MeasurableSpace (ℕ → E)) :=
    le_antisymm (iSup_le fun n ↦ ℱ.le n)
      (iSup_le fun n ↦ le_iSup_of_le n (Filtration.adapted_piLE n).comap_le)
  have hg_int : Integrable g P := (integrable_const (1 : ℝ)).indicator hS
  have hg_sm : StronglyMeasurable[⨆ n, ℱ n] g := by
    rw [hsup]; exact (measurable_const.indicator hS).stronglyMeasurable
  have hl1' : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ κ.pathEventProb S (ω n)) - g) 1 P) atTop (𝓝 0) :=
    (hg_int.tendsto_eLpNorm_condExp (ℱ := ℱ) hg_sm).congr fun n ↦ eLpNorm_congr_ae <| by
      have hce := Measure.condExp_indicator_shift_iterate_markovChainLaw ν κ n hS
      rw [IsFixedPt.preimage_iterate hinv n] at hce; exact hce.sub EventuallyEq.rfl
  simpa only [Pi.sub_apply, Real.norm_eq_abs, pathEventProb_apply] using
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm le_rfl hl1'

/-- **Zero-one dichotomy** for `κ.pathEventProb S` under a finite `κ`-invariant measure `ν`. -/
theorem Invariant.ae_pathEventProb_eq_zero_or_one (hν : κ.Invariant ν) {S : Set (ℕ → E)}
    (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    ∀ᵐ x ∂ν, κ.pathEventProb S x = 0 ∨ κ.pathEventProb S x = 1 := by
  let P := markovChainLaw ν κ
  let h := κ.pathEventProb S
  have hm : Measurable h := κ.measurable_pathEventProb hS
  let φ : E → ℝ := fun x ↦ h x * (1 - h x)
  have hφ_meas : Measurable φ := hm.mul (measurable_const.sub hm)
  have hφ_nn (x : E) : 0 ≤ φ x :=
    mul_nonneg (κ.pathEventProb_nonneg S x) (sub_nonneg.mpr (κ.pathEventProb_le_one S x))
  have hφ_int : Integrable φ ν :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]
      nlinarith [κ.pathEventProb_nonneg S x, κ.pathEventProb_le_one S x])
  have hpt (n : ℕ) (ω : ℕ → E) : φ (ω n) ≤ |h (ω n) - S.indicator (1 : (ℕ → E) → ℝ) ω| := by
    have hu0 : 0 ≤ h (ω n) := κ.pathEventProb_nonneg S (ω n)
    have hu1 : h (ω n) ≤ 1 := κ.pathEventProb_le_one S (ω n)
    by_cases hω : ω ∈ S
    · simp only [hω, indicator_of_mem, Pi.one_apply, abs_of_nonpos (sub_nonpos.mpr hu1), neg_sub]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hu1) hu1
    · simp only [hω, not_false_eq_true, indicator_of_notMem, sub_zero, abs_of_nonneg hu0]
      exact mul_le_of_le_one_right hu0 (by linarith)
  have hbound (n : ℕ) : ∫ x, φ x ∂ν ≤ ∫ ω, |h (ω n) - S.indicator (1 : (ℕ → E) → ℝ) ω| ∂P := by
    have hmap : P.map (fun ω ↦ ω n) = ν := by rw [Measure.markovChainLaw_map_eval, hν.pow_comp n]
    rw [show ∫ x, φ x ∂ν = ∫ ω, φ (ω n) ∂P by
      rw [← hmap, integral_map (measurable_pi_apply n).aemeasurable hφ_meas.aestronglyMeasurable]]
    have hpull {g : E → ℝ} (hg : Integrable g ν) : Integrable (fun ω ↦ g (ω n)) P :=
      (integrable_map_measure (hmap ▸ hg.aestronglyMeasurable)
        (measurable_pi_apply n).aemeasurable).mp (hmap ▸ hg)
    exact integral_mono (hpull hφ_int)
      ((hpull (κ.integrable_pathEventProb ν hS)).sub ((integrable_const 1).indicator hS)).abs
      (hpt n)
  have hint_zero : ∫ x, φ x ∂ν = 0 := le_antisymm
    (ge_of_tendsto' (tendsto_integral_abs_pathEventProb_sub_indicator hS hinv) hbound)
    (integral_nonneg hφ_nn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hφ_nn hφ_int).mp hint_zero] with x hx
  exact (mul_eq_zero.mp hx).imp id fun h1 ↦ (sub_eq_zero.mp h1).symm

private lemma Invariant.pathEventProb_ae_eq_indicator (hν : κ.Invariant ν) {S : Set (ℕ → E)}
    (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    κ.pathEventProb S =ᵐ[ν] ({x : E | κ.pathEventProb S x = 1} : Set E).indicator (1 : E → ℝ) := by
  filter_upwards [hν.ae_pathEventProb_eq_zero_or_one hS hinv] with x hx
  rcases hx with h0 | h1
  · have hnot : x ∉ ({y : E | κ.pathEventProb S y = 1} : Set E) := fun hy ↦ by
      linarith [show κ.pathEventProb S x = 1 from hy]
    rw [indicator_of_notMem hnot, h0]
  · rw [indicator_of_mem (show x ∈ {y : E | κ.pathEventProb S y = 1} from h1), Pi.one_apply, h1]

/-- `{x | κ.pathEventProb S x = 1}` is `ν`-almost absorbing for shift-invariant measurable `S`. -/
theorem Invariant.isAEAbsorbing_setOf_pathEventProb_eq_one (hν : κ.Invariant ν) {S : Set (ℕ → E)}
    (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    κ.IsAEAbsorbing ν {x : E | κ.pathEventProb S x = 1} := by
  have hB : MeasurableSet {x : E | κ.pathEventProb S x = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage (κ.measurable_pathEventProb hS)
  exact isAEAbsorbing_iff_isAEHarmonic_indicator.mpr ⟨hB,
    (κ.isAEHarmonic_pathEventProb ν hS hinv).congr_ae hν (measurable_const.indicator hB)
      (hν.pathEventProb_ae_eq_indicator hS hinv)⟩

/-- Real path-law identity `(markovChainLaw ν κ).real S = ν.real {x | κ.pathEventProb S x = 1}`. -/
theorem Invariant.markovChainLaw_measureReal_eq_pathEventProb_eq_one (hν : κ.Invariant ν)
    {S : Set (ℕ → E)} (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    (markovChainLaw ν κ).real S = ν.real {x : E | κ.pathEventProb S x = 1} := by
  have hB : MeasurableSet {x : E | κ.pathEventProb S x = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage (κ.measurable_pathEventProb hS)
  rw [← κ.integral_pathEventProb ν hS,
    integral_congr_ae (hν.pathEventProb_ae_eq_indicator hS hinv), integral_indicator_one hB]

/-- Path-law identity `markovChainLaw ν κ S = ν {x | κ.pathEventProb S x = 1}`. -/
theorem Invariant.markovChainLaw_apply_eq_pathEventProb_eq_one (hν : κ.Invariant ν)
    {S : Set (ℕ → E)} (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    markovChainLaw ν κ S = ν {x : E | κ.pathEventProb S x = 1} :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ S) (measure_ne_top ν _)).mp
    (hν.markovChainLaw_measureReal_eq_pathEventProb_eq_one hS hinv)

/-- **Initial-coordinate collapse** of shift-invariant path events modulo `markovChainLaw ν κ`. -/
theorem Invariant.indicator_ae_eq_indicator_pathEventProb_eq_one (hν : κ.Invariant ν)
    {S : Set (ℕ → E)} (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) :
    S.indicator (1 : (ℕ → E) → ℝ) =ᵐ[markovChainLaw ν κ]
      fun ω ↦ ({x : E | κ.pathEventProb S x = 1} : Set E).indicator (1 : E → ℝ) (ω 0) := by
  let P := markovChainLaw ν κ
  let B : Set E := {x : E | κ.pathEventProb S x = 1}
  let A₀ : Set (ℕ → E) := (fun ω : ℕ → E ↦ ω 0) ⁻¹' B
  have hB_meas : MeasurableSet B :=
    (measurableSet_singleton (1 : ℝ)).preimage (κ.measurable_pathEventProb hS)
  have hA₀_pi0 : MeasurableSet[Filtration.piLE 0] A₀ := Filtration.adapted_piLE 0 hB_meas
  have hA₀_meas : MeasurableSet A₀ := Filtration.le _ 0 _ hA₀_pi0
  have hce0 : P[S.indicator (1 : (ℕ → E) → ℝ) | Filtration.piLE 0] =ᵐ[P]
      A₀.indicator (1 : (ℕ → E) → ℝ) := by
    have hraw := Measure.condExp_indicator_shift_iterate_markovChainLaw ν κ 0 hS
    simp only [Function.iterate_zero, preimage_id] at hraw
    have hae_B : κ.pathEventProb S =ᵐ[ν] B.indicator (1 : E → ℝ) :=
      hν.pathEventProb_ae_eq_indicator hS hinv
    rw [← markovChainLaw_map_eval_zero ν κ] at hae_B
    filter_upwards [hraw, (ae_map_iff (measurable_pi_apply 0).aemeasurable
      (measurableSet_eq_fun (κ.measurable_pathEventProb hS)
        (measurable_const.indicator hB_meas))).mp hae_B] with ω h1 h2
    rw [h1, ← pathEventProb_apply, h2]
    by_cases hω : ω 0 ∈ B
    · simp [A₀, hω]; rfl
    · simp [A₀, hω]
  have hinter_real : P.real (S ∩ A₀) = P.real A₀ := by
    have hg : Integrable (S.indicator (1 : (ℕ → E) → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hS
    have h1 : P.real (S ∩ A₀) = ∫ ω in A₀, S.indicator (1 : (ℕ → E) → ℝ) ω ∂P := by
      rw [← integral_indicator_one (hS.inter hA₀_meas), ← integral_indicator hA₀_meas]
      congr 1; ext ω; by_cases hA : ω ∈ A₀ <;> by_cases hSm : ω ∈ S <;> simp [hA, hSm]
    rw [h1, ← setIntegral_condExp (Filtration.le _ 0) hg hA₀_pi0,
      setIntegral_congr_ae hA₀_meas (hce0.mono fun ω hω hmem ↦ hω), ← integral_indicator hA₀_meas,
      indicator_indicator, inter_self, integral_indicator_one hA₀_meas]
  have hinter : P (S ∩ A₀) = P A₀ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp hinter_real
  have hPS_eq : P S = P A₀ := by
    rw [hν.markovChainLaw_apply_eq_pathEventProb_eq_one hS hinv]
    nth_rw 1 [← markovChainLaw_map_eval_zero ν κ]
    rw [Measure.map_apply (measurable_pi_apply 0) hB_meas]
  have hdiff1 : P (S \ A₀) = 0 := by
    have hadd := measure_inter_add_sdiff S hA₀_meas (μ := P); rw [hinter, ← hPS_eq] at hadd
    exact (ENNReal.add_left_inj (measure_ne_top P S)).mp (by simpa [add_comm] using hadd)
  have hdiff2 : P (A₀ \ S) = 0 := by
    have hadd := measure_inter_add_sdiff A₀ hS (μ := P); rw [inter_comm, hinter] at hadd
    exact (ENNReal.add_left_inj (measure_ne_top P A₀)).mp (by simpa [add_comm] using hadd)
  have hnull : markovChainLaw ν κ {ω | ¬ (ω ∈ S ↔ ω ∈ A₀)} = 0 :=
    measure_mono_null (fun ω hω ↦ by by_cases hs : ω ∈ S <;> by_cases ha : ω ∈ A₀ <;> simp_all)
      (measure_union_null hdiff1 hdiff2)
  filter_upwards [ae_iff.mpr hnull] with ω hiff
  change S.indicator (1 : (ℕ → E) → ℝ) ω = B.indicator (1 : E → ℝ) (ω 0)
  by_cases hωS : ω ∈ S
  · have hωB : ω 0 ∈ B := hiff.mp hωS; simp [hωS, hωB]
  · have hωB : ω 0 ∉ B := fun hb ↦ hωS (hiff.mpr hb); simp [hωS, hωB]
end ShiftInvariantCollapse
/-! ### 3. Four-way characterization of path-space ergodicity -/

private lemma integrable_and_integral_coord_zero {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] {ν : Measure E} {f : E → ℝ} (hf : Integrable f ν) :
    Integrable (fun ω : ℕ → E ↦ f (ω 0)) (markovChainLaw ν κ) ∧
      ∫ ω, f (ω 0) ∂markovChainLaw ν κ = ∫ x, f x ∂ν := by
  have hmap0 := markovChainLaw_map_eval_zero ν κ
  exact ⟨(integrable_map_measure (hmap0.symm ▸ hf.aestronglyMeasurable)
      (measurable_pi_apply 0).aemeasurable).mp (hmap0.symm ▸ hf),
    by rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (hmap0.symm ▸ hf.aestronglyMeasurable), hmap0]⟩

section ErgodicTFAE
variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} [IsMarkovKernel κ]
  {ν : Measure E} [IsProbabilityMeasure ν]

private lemma ergodic_imp_forall_isAEHarmonic_ae_eq_const (hν : κ.Invariant ν)
    (herg : Ergodic (shift E) (markovChainLaw ν κ)) :
    ∀ h : E → ℝ, (∃ C : ℝ, ∀ x, |h x| ≤ C) → κ.IsAEHarmonic ν h →
      ∃ c : ℝ, h =ᵐ[ν] Function.const E c := by
  intro h ⟨C, hC⟩ hh
  let P := markovChainLaw ν κ
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ E)
  let Bnd : ℝ := max C 0
  have hBnd (x : E) : |h x| ≤ Bnd := (hC x).trans (le_max_left C 0)
  have hcoord_int (n : ℕ) : Integrable (fun ω : ℕ → E ↦ h (ω n)) P :=
    Integrable.of_bound (hh.measurable.comp (measurable_pi_apply n)).aestronglyMeasurable Bnd
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hBnd (ω n)))
  have hint_h : Integrable h ν := Integrable.of_bound hh.measurable.aestronglyMeasurable Bnd
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hBnd x))
  let c : ℝ := ∫ x, h x ∂ν
  refine ⟨c, ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hfin ↦ hint_h.integrableOn)
    (fun s hs hfin ↦ integrableOn_const) fun A hA hfin ↦ ?_⟩
  let A₀ : Set (ℕ → E) := (fun ω : ℕ → E ↦ ω 0) ⁻¹' A
  have hA₀_pi0 : MeasurableSet[ℱ 0] A₀ := Filtration.adapted_piLE 0 hA
  have hA₀_meas : MeasurableSet A₀ := ℱ.le 0 _ hA₀_pi0
  have hstep_int (n : ℕ) : ∫ ω in A₀, h (ω n) ∂P = ∫ ω in A₀, h (ω 0) ∂P := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let f : (ℕ → E) → ℝ := fun u ↦ h (u 1)
      have hf_int : Integrable f (markovChainLaw ((κ ^ n : Kernel E E) ∘ₘ ν) κ) :=
        Integrable.of_bound (hh.measurable.comp (measurable_pi_apply (1 : ℕ))).aestronglyMeasurable
          Bnd (Eventually.of_forall fun u ↦ (Real.norm_eq_abs _).trans_le (hBnd (u 1)))
      have hce := Measure.condExp_shift_iterate_markovChainLaw ν κ n hf_int
      have hstep_fn : (fun ω : ℕ → E ↦ f ((shift E)^[n] ω)) = fun ω ↦ h (ω (n + 1)) := by
        ext ω; simp [f, shift_iterate_apply, Nat.add_comm]
      rw [hstep_fn] at hce
      have hdirac (x : E) : ∫ y, f y ∂markovChainLaw (Measure.dirac x) κ = ∫ z, h z ∂(κ x) := by
        have hmap1 : (markovChainLaw (Measure.dirac x) κ).map (fun y ↦ y 1) = κ x := by
          rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
        rw [← hmap1, integral_map (measurable_pi_apply 1).aemeasurable
          hh.measurable.aestronglyMeasurable]
      have hae_harm : ∀ᵐ ω ∂P, ∫ z, h z ∂(κ (ω n)) = h (ω n) := by
        have hae_ν := hh.ae_integral_eq
        rw [← hν.pow_comp n, ← Measure.markovChainLaw_map_eval] at hae_ν
        exact (ae_map_iff (measurable_pi_apply n).aemeasurable
          (measurableSet_eq_fun hh.measurable.stronglyMeasurable.integral_kernel.measurable
            hh.measurable)).mp hae_ν
      rw [← setIntegral_condExp (ℱ.le n) (hcoord_int (n + 1)) (ℱ.mono (Nat.zero_le n) _ hA₀_pi0),
        setIntegral_congr_ae hA₀_meas ((hce.trans (by
          filter_upwards [hae_harm] with ω hω using by rw [hdirac, hω])).mono
          fun ω hω hmem ↦ hω), ih]
  let F : (ℕ → E) → ℝ := fun ω ↦ h (ω 0)
  have hfn (n : ℕ) : birkhoffAverage ℝ (shift E) F n =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, h (ω k) := by
    ext ω; simp [birkhoffAverage, birkhoffSum, F, shift_iterate_apply]
  have hbirk_int (n : ℕ) : Integrable (birkhoffAverage ℝ (shift E) F n) P := by
    rw [hfn n]; exact (integrable_finsetSum _ fun k hk ↦ hcoord_int k).const_mul _
  have hbirk_set : (fun n : ℕ ↦ ∫ ω in A₀, birkhoffAverage ℝ (shift E) F n ω ∂P) =ᶠ[atTop]
      Function.const ℕ (∫ ω in A₀, h (ω 0) ∂P) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    rw [hfn n, integral_const_mul, integral_finsetSum _ fun k hk ↦ (hcoord_int k).integrableOn]
    simp_rw [hstep_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul, Function.const_apply]
  have hl1 : Tendsto (fun n ↦ ∫ ω, |birkhoffAverage ℝ (shift E) F n ω - c| ∂P) atTop (𝓝 0) := by
    refine (herg.tendsto_integral_abs_birkhoffAverage_sub_average (hcoord_int 0)).congr fun n ↦ ?_
    congr 1; ext ω; rw [average_eq_integral, (integrable_and_integral_coord_zero κ hint_h).2]
  have hset_lim : Tendsto (fun n ↦ ∫ ω in A₀, birkhoffAverage ℝ (shift E) F n ω ∂P) atTop
      (𝓝 (∫ ω in A₀, c ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hl1
    rw [Real.norm_eq_abs, ← integral_sub (hbirk_int n).integrableOn integrableOn_const]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral ((hbirk_int n).sub (integrable_const c)).abs
        (Eventually.of_forall fun ω ↦ abs_nonneg _))
  have heq_A₀ : ∫ ω in A₀, h (ω 0) ∂P = ∫ ω in A₀, c ∂P :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hbirk_set.symm) hset_lim
  have hmap0 := markovChainLaw_map_eval_zero ν κ
  simp only [Function.const_apply]
  rw [← hmap0, setIntegral_map hA (hmap0.symm ▸ hh.measurable.aestronglyMeasurable)
      (measurable_pi_apply 0).aemeasurable,
    setIntegral_map hA measurable_const.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable, heq_A₀]

private lemma forall_isAEHarmonic_imp_forall_isAEAbsorbing
    (hharm : ∀ h : E → ℝ, (∃ C : ℝ, ∀ x, |h x| ≤ C) → κ.IsAEHarmonic ν h →
      ∃ c : ℝ, h =ᵐ[ν] Function.const E c) :
    ∀ B : Set E, κ.IsAEAbsorbing ν B → ν B = 0 ∨ ν B = 1 := by
  intro B hB
  obtain ⟨c, hc⟩ := hharm (B.indicator 1) ⟨1, fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]⟩
    (isAEAbsorbing_iff_isAEHarmonic_indicator.mp hB).2
  by_cases hc1 : c = 1
  · right; rw [← prob_compl_eq_zero_iff hB.measurableSet]
    exact measure_mono_null (fun x hx ↦ by simp [Function.const_apply, hc1, show x ∉ B from hx]) hc
  · left; exact measure_mono_null (fun x hx ↦ by simp [Function.const_apply, hx, Ne.symm hc1]) hc

private lemma forall_isAEAbsorbing_imp_ergodic (hν : κ.Invariant ν)
    (habs : ∀ B : Set E, κ.IsAEAbsorbing ν B → ν B = 0 ∨ ν B = 1) :
    Ergodic (shift E) (markovChainLaw ν κ) := by
  refine Ergodic.of_preimage_eq hν.measurePreserving_shift_markovChainLaw fun S hS hinv ↦ ?_
  have hB := hν.isAEAbsorbing_setOf_pathEventProb_eq_one hS hinv
  have hP := hν.markovChainLaw_apply_eq_pathEventProb_eq_one hS hinv
  rcases habs _ hB with h0 | h1
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa [hP] using h0)))
  · exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inl (ae_iff.mpr ((prob_compl_eq_zero_iff hS).mpr (hP.trans h1))))

private lemma ergodic_imp_extremal (herg : Ergodic (shift E) (markovChainLaw ν κ))
    (ν₁ ν₂ : Measure E) (hprob₁ : IsProbabilityMeasure ν₁) (hprob₂ : IsProbabilityMeasure ν₂)
    (hinv₁ : κ.Invariant ν₁) (hinv₂ : κ.Invariant ν₂) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hcomb : ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂) : ν₁ = ν ∧ ν₂ = ν := by
  have hP_comb : markovChainLaw ν κ =
      ENNReal.ofReal t • markovChainLaw ν₁ κ + ENNReal.ofReal (1 - t) • markovChainLaw ν₂ κ := by
    simp only [Measure.markovChainLaw_eq_comp]
    rw [hcomb, Measure.comp_add, Measure.comp_smul, Measure.comp_smul]
  have ha_ne : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
  have hb_ne : ENNReal.ofReal (1 - t) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne'
  have hP₁_eq : markovChainLaw ν₁ κ = markovChainLaw ν κ :=
    herg.eq_of_absolutelyContinuous hinv₁.measurePreserving_shift_markovChainLaw
      (hP_comb ▸ (Measure.absolutelyContinuous_smul ha_ne).add_right _)
  have hP₂_eq : markovChainLaw ν₂ κ = markovChainLaw ν κ :=
    herg.eq_of_absolutelyContinuous hinv₂.measurePreserving_shift_markovChainLaw
      ((hP_comb.trans (add_comm _ _)) ▸ (Measure.absolutelyContinuous_smul hb_ne).add_right _)
  exact ⟨by rw [← markovChainLaw_map_eval_zero ν₁ κ, ← markovChainLaw_map_eval_zero ν κ, hP₁_eq],
    by rw [← markovChainLaw_map_eval_zero ν₂ κ, ← markovChainLaw_map_eval_zero ν κ, hP₂_eq]⟩

private lemma extremal_imp_forall_isAEAbsorbing (hν : κ.Invariant ν)
    (hext : ∀ (ν₁ ν₂ : Measure E), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      κ.Invariant ν₁ → κ.Invariant ν₂ → ∀ t : ℝ, 0 < t → t < 1 →
      ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ → ν₁ = ν ∧ ν₂ = ν)
    (B : Set E) (hB : κ.IsAEAbsorbing ν B) : ν B = 0 ∨ ν B = 1 := by
  by_contra hnot; push Not at hnot; obtain ⟨hne0, hne1⟩ := hnot
  have hBc_ne0 : ν Bᶜ ≠ 0 := fun h0 ↦ hne1 ((prob_compl_eq_zero_iff hB.measurableSet).mp h0)
  have hB_top : ν B ≠ ⊤ := measure_ne_top ν B
  have hBc_top : ν Bᶜ ≠ ⊤ := measure_ne_top ν Bᶜ
  let t : ℝ := ν.real B
  have ht0 : 0 < t := ENNReal.toReal_pos hne0 hB_top
  have ht1 : t < 1 := ENNReal.toReal_one ▸
    (ENNReal.toReal_lt_toReal hB_top ENNReal.one_ne_top).mpr (lt_of_le_of_ne prob_le_one hne1)
  let ν₁ : Measure E := (ν B)⁻¹ • ν.restrict B
  let ν₂ : Measure E := (ν Bᶜ)⁻¹ • ν.restrict Bᶜ
  have hinv₁ : κ.Invariant ν₁ := by
    rw [Invariant, Measure.comp_smul, (hν.restrict_of_isAEAbsorbing hB).def]
  have hinv₂ : κ.Invariant ν₂ := by
    rw [Invariant, Measure.comp_smul, (hν.restrict_of_isAEAbsorbing hB.compl).def]
  have hcomb : ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ := by
    have hsum : ν.real B + ν.real Bᶜ = 1 := probReal_add_probReal_compl hB.measurableSet
    have h1t : ENNReal.ofReal (1 - t) = ν Bᶜ := by
      rw [show 1 - t = ν.real Bᶜ by linarith, measureReal_def, ENNReal.ofReal_toReal hBc_top]
    have ht : ENNReal.ofReal t = ν B := by
      dsimp only [t]; rw [measureReal_def, ENNReal.ofReal_toReal hB_top]
    rw [ht, h1t]; simp only [ν₁, ν₂, smul_smul, ENNReal.mul_inv_cancel hne0 hB_top,
      ENNReal.mul_inv_cancel hBc_ne0 hBc_top, one_smul]
    exact (Measure.restrict_add_restrict_compl hB.measurableSet).symm
  have hν₁_eq : ν₁ = ν := (hext ν₁ ν₂ ⟨by simp [ν₁, ENNReal.inv_mul_cancel hne0 hB_top]⟩
    ⟨by simp [ν₂, ENNReal.inv_mul_cancel hBc_ne0 hBc_top]⟩ hinv₁ hinv₂ t ht0 ht1 hcomb).1
  exact hne1 (hν₁_eq ▸ by simp [ν₁, hB.measurableSet, ENNReal.inv_mul_cancel hne0 hB_top])

/-- **Four-way characterization of path-space ergodicity for stationary Markov chains.** -/
theorem Invariant.ergodic_shift_markovChainLaw_tfae (hν : κ.Invariant ν) :
    List.TFAE
      [Ergodic (shift E) (markovChainLaw ν κ),
       ∀ h : E → ℝ, (∃ C : ℝ, ∀ x, |h x| ≤ C) → κ.IsAEHarmonic ν h →
         ∃ c : ℝ, h =ᵐ[ν] Function.const E c,
       ∀ B : Set E, κ.IsAEAbsorbing ν B → ν B = 0 ∨ ν B = 1,
       ∀ (ν₁ ν₂ : Measure E), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
         κ.Invariant ν₁ → κ.Invariant ν₂ → ∀ t : ℝ, 0 < t → t < 1 →
         ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ → ν₁ = ν ∧ ν₂ = ν] := by
  tfae_have 1 → 2 := ergodic_imp_forall_isAEHarmonic_ae_eq_const hν
  tfae_have 2 → 3 := forall_isAEHarmonic_imp_forall_isAEAbsorbing
  tfae_have 3 → 1 := forall_isAEAbsorbing_imp_ergodic hν
  tfae_have 1 → 4 := ergodic_imp_extremal; tfae_have 4 → 3 := extremal_imp_forall_isAEAbsorbing hν
  tfae_finish

/-- Equivalence of shift ergodicity and constancy of bounded harmonic observables. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_isAEHarmonic (hν : κ.Invariant ν) :
    Ergodic (shift E) (markovChainLaw ν κ) ↔
      ∀ h : E → ℝ, (∃ C : ℝ, ∀ x, |h x| ≤ C) → κ.IsAEHarmonic ν h →
        ∃ c : ℝ, h =ᵐ[ν] Function.const E c :=
  ⟨ergodic_imp_forall_isAEHarmonic_ae_eq_const hν,
   fun hh ↦ forall_isAEAbsorbing_imp_ergodic hν (forall_isAEHarmonic_imp_forall_isAEAbsorbing hh)⟩

/-- Equivalence of shift ergodicity and `{0, 1}` triviality of `ν`-almost-absorbing sets. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_isAEAbsorbing (hν : κ.Invariant ν) :
    Ergodic (shift E) (markovChainLaw ν κ) ↔
      ∀ B : Set E, κ.IsAEAbsorbing ν B → ν B = 0 ∨ ν B = 1 :=
  ⟨fun he ↦ forall_isAEHarmonic_imp_forall_isAEAbsorbing
      (ergodic_imp_forall_isAEHarmonic_ae_eq_const hν he), forall_isAEAbsorbing_imp_ergodic hν⟩

/-- Equivalence of shift ergodicity and extremality of `ν` among invariant probabilities. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_extremal (hν : κ.Invariant ν) :
    Ergodic (shift E) (markovChainLaw ν κ) ↔
      ∀ (ν₁ ν₂ : Measure E), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        κ.Invariant ν₁ → κ.Invariant ν₂ → ∀ t : ℝ, 0 < t → t < 1 →
        ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ → ν₁ = ν ∧ ν₂ = ν :=
  ⟨ergodic_imp_extremal,
   fun hx ↦ forall_isAEAbsorbing_imp_ergodic hν (extremal_imp_forall_isAEAbsorbing hν hx)⟩

/-- Equivalence of constancy of bounded harmonic observables and `{0, 1}` absorption triviality. -/
theorem Invariant.isAEHarmonic_iff_isAEAbsorbing (hν : κ.Invariant ν) :
    (∀ h : E → ℝ, (∃ C : ℝ, ∀ x, |h x| ≤ C) → κ.IsAEHarmonic ν h →
      ∃ c : ℝ, h =ᵐ[ν] Function.const E c) ↔
      ∀ B : Set E, κ.IsAEAbsorbing ν B → ν B = 0 ∨ ν B = 1 :=
  hν.ergodic_shift_markovChainLaw_iff_isAEHarmonic.symm.trans
    hν.ergodic_shift_markovChainLaw_iff_isAEAbsorbing

/-- Equivalence of constancy of bounded harmonic observables and extremality of `ν`. -/
theorem Invariant.isAEHarmonic_iff_extremal (hν : κ.Invariant ν) :
    (∀ h : E → ℝ, (∃ C : ℝ, ∀ x, |h x| ≤ C) → κ.IsAEHarmonic ν h →
      ∃ c : ℝ, h =ᵐ[ν] Function.const E c) ↔
      ∀ (ν₁ ν₂ : Measure E), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        κ.Invariant ν₁ → κ.Invariant ν₂ → ∀ t : ℝ, 0 < t → t < 1 →
        ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ → ν₁ = ν ∧ ν₂ = ν :=
  hν.ergodic_shift_markovChainLaw_iff_isAEHarmonic.symm.trans
    hν.ergodic_shift_markovChainLaw_iff_extremal

/-- Equivalence of `{0, 1}` triviality of `ν`-almost-absorbing sets and extremality of `ν`. -/
theorem Invariant.isAEAbsorbing_iff_extremal (hν : κ.Invariant ν) :
    (∀ B : Set E, κ.IsAEAbsorbing ν B → ν B = 0 ∨ ν B = 1) ↔
      ∀ (ν₁ ν₂ : Measure E), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        κ.Invariant ν₁ → κ.Invariant ν₂ → ∀ t : ℝ, 0 < t → t < 1 →
        ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ → ν₁ = ν ∧ ν₂ = ν :=
  hν.ergodic_shift_markovChainLaw_iff_isAEAbsorbing.symm.trans
    hν.ergodic_shift_markovChainLaw_iff_extremal
end ErgodicTFAE
/-! ### 4. Irreducible Markov chain ergodicity and strong law of large numbers -/

private lemma pow_apply_eq_indicator_of_forall {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    {B : Set E} (hB : MeasurableSet B)
    (hstep : ∀ x : E, κ x B = B.indicator (1 : E → ℝ≥0∞) x) (n : ℕ) (x : E) :
    (κ ^ n) x B = B.indicator (1 : E → ℝ≥0∞) x := by
  induction n generalizing x with
  | zero =>
      rw [show (κ ^ 0 : Kernel E E) = Kernel.id from rfl, Kernel.id_apply,
        Measure.dirac_apply' x hB]
  | succ n ih =>
      rw [Nat.add_comm n 1, pow_add, pow_one, Kernel.comp_apply' _ _ _ hB,
        lintegral_congr hstep, lintegral_indicator_one hB, ih x]

section IrreducibleErgodic
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
  {κ : Kernel E E} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
  {ν : Measure E} [IsProbabilityMeasure ν]

private lemma Invariant.apply_singleton_ne_zero_of_isIrreducible (hν : κ.Invariant ν) (y : E) :
    ν {y} ≠ 0 := by
  have : Countable E := countable_of_isIrreducible_count (κ := κ)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, ν {x₀} ≠ 0 := by
    by_contra h; have hone : ν Set.univ = 1 := measure_univ
    have h0 : ν = 0 := Measure.ext_iff_singleton.mpr fun x ↦ by simpa using not_exists.mp h x
    simp [h0] at hone
  obtain ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) x₀ y
  have hle : (κ ^ n) x₀ {y} * ν {x₀} ≤ ν {y} := by
    nth_rw 2 [← hν.pow_comp n]
    rw [Measure.bind_apply (measurableSet_singleton y) (κ ^ n).aemeasurable,
      ← lintegral_singleton' ((κ ^ n).measurable_coe (measurableSet_singleton y))]
    exact setLIntegral_le_lintegral _ _
  exact ((ENNReal.mul_pos hn.ne' hx₀).trans_le hle).ne'

/-- **Shift ergodicity of irreducible stationary Markov chains.** -/
theorem Invariant.ergodic_markovChainLaw_of_isIrreducible (hν : κ.Invariant ν) :
    Ergodic (shift E) (markovChainLaw ν κ) := by
  rw [hν.ergodic_shift_markovChainLaw_iff_isAEAbsorbing]
  intro B hB
  have hae := hB.ae_apply_eq_indicator
  have hpt : ∀ x : E, κ x B = B.indicator (1 : E → ℝ≥0∞) x := fun x ↦ by
    by_contra hne
    have hzero : ν {z : E | κ z B ≠ B.indicator (1 : E → ℝ≥0∞) z} = 0 := hae
    exact hν.apply_singleton_ne_zero_of_isIrreducible x
      (measure_mono_null (singleton_subset_iff.mpr hne) hzero)
  by_cases hne : B.Nonempty
  · right; obtain ⟨x, hx⟩ := hne
    have huniv : B = Set.univ := by
      ext y; simp only [mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) x y
      by_contra hy
      have hBn : (κ ^ n) x B = 1 := by
        simpa [hx] using pow_apply_eq_indicator_of_forall hB.measurableSet hpt n x
      exact hn.ne' (measure_mono_null (singleton_subset_iff.mpr hy)
        ((prob_compl_eq_zero_iff hB.measurableSet).mpr hBn))
    rw [huniv, measure_univ]
  · left; rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- **Uniqueness of the invariant probability measure** for an irreducible Markov kernel. -/
theorem Invariant.eq_of_isIrreducible (hν : κ.Invariant ν) (μ : Measure E)
    [IsProbabilityMeasure μ] (hμ : κ.Invariant μ) : μ = ν := by
  let ρ : Measure E := ENNReal.ofReal (2⁻¹ : ℝ) • ν + ENNReal.ofReal (1 - 2⁻¹ : ℝ) • μ
  have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two]; simp
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, hhalf, add_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top⟩
  have hρ_inv : κ.Invariant ρ := by
    rw [Invariant, Measure.comp_add, Measure.comp_smul, Measure.comp_smul, hν.def, hμ.def]
  have hext := (hρ_inv.ergodic_shift_markovChainLaw_iff_extremal.mp
    hρ_inv.ergodic_markovChainLaw_of_isIrreducible)
    ν μ inferInstance inferInstance hν hμ (2⁻¹ : ℝ) (by norm_num) (by norm_num) rfl
  exact hext.2.trans hext.1.symm

/-- **Almost-sure Strong Law of Large Numbers** for irreducible stationary Markov chains. -/
theorem Invariant.ae_tendsto_cesaro_of_isIrreducible (hν : κ.Invariant ν) {f : E → ℝ}
    (hf : Integrable f ν) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨hF_int, hF_eq⟩ := integrable_and_integral_coord_zero κ hf
  filter_upwards [hν.ergodic_markovChainLaw_of_isIrreducible.ae_tendsto_birkhoffAverage_integral
    hF_int] with ω hω
  rw [hF_eq] at hω
  exact hω.congr fun n ↦ by simp [birkhoffAverage, birkhoffSum, shift_iterate_apply]

/-- **$L^1$ Strong Law of Large Numbers** for irreducible stationary Markov chains. -/
theorem Invariant.tendsto_integral_abs_cesaro_of_isIrreducible (hν : κ.Invariant ν) {f : E → ℝ}
    (hf : Integrable f ν) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂ν| ∂markovChainLaw ν κ)
      atTop (𝓝 0) := by
  obtain ⟨hF_int, hF_eq⟩ := integrable_and_integral_coord_zero κ hf
  have herg := hν.ergodic_markovChainLaw_of_isIrreducible
  refine (herg.tendsto_integral_abs_birkhoffAverage_sub_average hF_int).congr fun n ↦ ?_
  congr 1; ext ω; rw [average_eq_integral, hF_eq]
  congr 2; simp [birkhoffAverage, birkhoffSum, shift_iterate_apply]
end IrreducibleErgodic
end ProbabilityTheory.Kernel
namespace ProbabilityTheory
/-! ### 5. Periodic separation and nontrivial witnesses on `Bool` -/

section BoolSeparation
/-- The deterministic state-swap Markov kernel `b ↦ Measure.dirac (!b)` on `Bool`. -/
noncomputable def swapBoolKernel : Kernel Bool Bool :=
  Kernel.deterministic Bool.not (measurable_of_countable Bool.not)

/-- Definitional expansion of `swapBoolKernel`. -/
lemma swapBoolKernel_def :
    swapBoolKernel = Kernel.deterministic Bool.not (measurable_of_countable Bool.not) := by rfl

/-- Pointwise evaluation of `swapBoolKernel`. -/
@[simp, grind =] lemma swapBoolKernel_apply (b : Bool) : swapBoolKernel b = Measure.dirac (!b) := by
  rw [swapBoolKernel_def, Kernel.deterministic_apply]

/-- `swapBoolKernel` is a Markov kernel on `Bool`. -/
scoped instance instIsMarkovKernelSwapBoolKernel : IsMarkovKernel swapBoolKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.deterministic Bool.not _))

/-- `swapBoolKernel` is irreducible with respect to counting measure on `Bool`. -/
scoped instance instIsIrreducibleCountSwapBoolKernel : swapBoolKernel.IsIrreducible Measure.count :=
  Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦ by
    rw [swapBoolKernel_def, Kernel.reaches_deterministic]
    exact if h : x = y then ⟨0, h⟩ else ⟨1, by cases x <;> cases y <;> simp_all⟩

/-- `uniformBoolMeasure` is invariant under `swapBoolKernel`. -/
theorem invariant_swapBoolKernel_uniformBoolMeasure :
    swapBoolKernel.Invariant uniformBoolMeasure := by
  rw [Kernel.Invariant, swapBoolKernel_def, Measure.deterministic_comp_eq_map]
  exact measurePreserving_not_uniformBoolMeasure.map_eq

/-- **Periodic ergodicity**: `markovChainLaw uniformBoolMeasure swapBoolKernel` is shift-ergodic. -/
theorem ergodic_shift_markovChainLaw_swapBoolKernel :
    Ergodic (shift Bool) (markovChainLaw uniformBoolMeasure swapBoolKernel) :=
  invariant_swapBoolKernel_uniformBoolMeasure.ergodic_markovChainLaw_of_isIrreducible

private def trueAtZero : Set (ℕ → Bool) := {ω | ω 0 = true}

private lemma abs_swapBoolKernel_inter_sub_sq (k : ℕ) :
    |(markovChainLaw uniformBoolMeasure swapBoolKernel).real
        ((shift Bool)^[k] ⁻¹' trueAtZero ∩ trueAtZero) -
      (markovChainLaw uniformBoolMeasure swapBoolKernel).real trueAtZero *
        (markovChainLaw uniformBoolMeasure swapBoolKernel).real trueAtZero| = 4⁻¹ := by
  let P := markovChainLaw uniformBoolMeasure swapBoolKernel
  have hPA : P.real trueAtZero = 2⁻¹ := by
    have hA_eq : P trueAtZero = uniformBoolMeasure {true} := by
      rw [← markovChainLaw_map_eval_zero uniformBoolMeasure swapBoolKernel,
        Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true)]; rfl
    simp [measureReal_def, hA_eq]
  have hPf : markovChainLaw (Measure.dirac false) swapBoolKernel
      ((shift Bool)^[k] ⁻¹' trueAtZero ∩ trueAtZero) = 0 :=
    measure_mono_null inter_subset_right
      (measure_mono_null (fun ω (hω : ω 0 = true) ↦ by simp [hω])
        (markovChainLaw_dirac_ae_apply_zero swapBoolKernel false))
  have hPt : markovChainLaw (Measure.dirac true) swapBoolKernel
      ((shift Bool)^[k] ⁻¹' trueAtZero ∩ trueAtZero) =
        Measure.dirac (Bool.not^[k] true) {true} := by
    have hinter_eq : ((shift Bool)^[k] ⁻¹' trueAtZero ∩ trueAtZero : Set (ℕ → Bool)) =ᵐ[
        markovChainLaw (Measure.dirac true) swapBoolKernel] {ω | ω k = true} := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero swapBoolKernel true] with ω hω
      simp [trueAtZero, hω, shift_iterate_apply]
    rw [measure_congr hinter_eq, Measure.markovChainLaw_setOf_apply_eq_comp,
      Measure.dirac_bind (swapBoolKernel ^ k).measurable, swapBoolKernel_def,
      Kernel.deterministic_pow, Kernel.deterministic_apply]
  have hP_inter : P ((shift Bool)^[k] ⁻¹' trueAtZero ∩ trueAtZero) =
      (2 : ℝ≥0∞)⁻¹ * Measure.dirac (Bool.not^[k] true) {true} := by
    change (markovChainLaw uniformBoolMeasure swapBoolKernel) _ = _
    rw [Measure.markovChainLaw_eq_comp, uniformBoolMeasure_def, Measure.comp_smul,
      Measure.comp_add, smul_apply, add_apply,
      Measure.dirac_bind swapBoolKernel.markovChainKernel.measurable,
      Measure.dirac_bind swapBoolKernel.markovChainKernel.measurable,
      Kernel.markovChainKernel_apply, Kernel.markovChainKernel_apply, hPf, hPt, zero_add,
      smul_eq_mul]
  rw [hPA, measureReal_def, hP_inter, ENNReal.toReal_mul]; cases Bool.not^[k] true <;> norm_num

/-- **Failure of weak mixing** for the periodic swap chain under `shift Bool`. -/
theorem not_isWeaklyMixing_shift_markovChainLaw_swapBoolKernel :
    ¬ MeasureTheory.IsWeaklyMixing (shift Bool)
      (markovChainLaw uniformBoolMeasure swapBoolKernel) := by
  intro hwm
  have hA : MeasurableSet trueAtZero :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hces := (MeasureTheory.isWeaklyMixing_prob_iff.mp hwm).2 hA hA
  have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      |(markovChainLaw uniformBoolMeasure swapBoolKernel).real
          ((shift Bool)^[k] ⁻¹' trueAtZero ∩ trueAtZero) -
        (markovChainLaw uniformBoolMeasure swapBoolKernel).real trueAtZero *
          (markovChainLaw uniformBoolMeasure swapBoolKernel).real trueAtZero|)
      =ᶠ[atTop] Function.const ℕ (4⁻¹ : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    simp_rw [abs_swapBoolKernel_inter_sub_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn0, one_mul, Function.const_apply]
  have hzero : (4⁻¹ : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hces
  norm_num at hzero

/-- **Failure of strong mixing** for the periodic swap chain under `shift Bool`. -/
theorem not_isStronglyMixing_shift_markovChainLaw_swapBoolKernel :
    ¬ MeasureTheory.IsStronglyMixing (shift Bool)
      (markovChainLaw uniformBoolMeasure swapBoolKernel) :=
  fun hsm ↦ not_isWeaklyMixing_shift_markovChainLaw_swapBoolKernel hsm.isWeaklyMixing

/-- `uniformBoolMeasure` is invariant under `Kernel.id : Kernel Bool Bool`. -/
theorem invariant_id_uniformBoolMeasure :
    (Kernel.id : Kernel Bool Bool).Invariant uniformBoolMeasure := Measure.id_comp

/-- The path measure `markovChainLaw uniformBoolMeasure Kernel.id` is shift-invariant. -/
theorem measurePreserving_shift_markovChainLaw_id_uniformBoolMeasure :
    MeasurePreserving (shift Bool) (markovChainLaw uniformBoolMeasure Kernel.id)
      (markovChainLaw uniformBoolMeasure Kernel.id) :=
  invariant_id_uniformBoolMeasure.measurePreserving_shift_markovChainLaw

private lemma isAEAbsorbing_id_uniformBoolMeasure_singleton_true :
    (Kernel.id : Kernel Bool Bool).IsAEAbsorbing uniformBoolMeasure {true} :=
  ⟨measurableSet_singleton true,
    Eventually.of_forall fun b ↦ by rw [Kernel.id_apply, Measure.dirac_apply' b .of_discrete]⟩

private lemma uniformBoolMeasure_singleton_ne_zero_and_ne_one (b : Bool) :
    uniformBoolMeasure {b} ≠ 0 ∧ uniformBoolMeasure {b} ≠ 1 := by
  rw [uniformBoolMeasure_singleton]
  refine ⟨ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top, fun h1 ↦ ?_⟩
  have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 * 1 := congrArg (2 * ·) h1
  rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h2; norm_num at h2

/-- **Failure of ergodicity** for `markovChainLaw uniformBoolMeasure Kernel.id`. -/
theorem not_ergodic_shift_markovChainLaw_id_uniformBoolMeasure :
    ¬ Ergodic (shift Bool) (markovChainLaw uniformBoolMeasure Kernel.id) := fun herg ↦
  ((invariant_id_uniformBoolMeasure.ergodic_shift_markovChainLaw_iff_isAEAbsorbing.mp herg) {true}
    isAEAbsorbing_id_uniformBoolMeasure_singleton_true).elim
    (uniformBoolMeasure_singleton_ne_zero_and_ne_one true).1
    (uniformBoolMeasure_singleton_ne_zero_and_ne_one true).2

private lemma not_isAEHarmonic_swapBoolKernel_indicator_true :
    ¬ swapBoolKernel.IsAEHarmonic uniformBoolMeasure (({true} : Set Bool).indicator 1) := by
  intro hh
  have hbad : true ∈ {b : Bool | ∫ y, ({true} : Set Bool).indicator (1 : Bool → ℝ) y
      ∂(swapBoolKernel b) ≠ ({true} : Set Bool).indicator (1 : Bool → ℝ) b} := by
    simp [swapBoolKernel_apply]
  have hzero : uniformBoolMeasure {b : Bool | ∫ y, ({true} : Set Bool).indicator (1 : Bool → ℝ) y
      ∂(swapBoolKernel b) ≠ ({true} : Set Bool).indicator (1 : Bool → ℝ) b} = 0 :=
    hh.ae_integral_eq
  exact (uniformBoolMeasure_singleton_ne_zero_and_ne_one true).1
    (measure_mono_null (singleton_subset_iff.mpr hbad) hzero)

/-- Nontrivial positive and negative separation witness for `IsAEHarmonic` on `Bool`. -/
theorem exists_nontrivial_isAEHarmonic_and_not_isAEHarmonic :
    ∃ (ν : Measure Bool) (κ : Kernel Bool Bool) (h₁ h₂ : Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧ κ.Invariant ν ∧
        Measurable h₁ ∧ Measurable h₂ ∧ κ.IsAEHarmonic ν h₁ ∧ ¬ κ.IsAEHarmonic ν h₂ :=
  ⟨uniformBoolMeasure, swapBoolKernel, Function.const Bool 1, ({true} : Set Bool).indicator 1,
    inferInstance, inferInstance, inferInstance, invariant_swapBoolKernel_uniformBoolMeasure,
    measurable_const, measurable_const.indicator (measurableSet_singleton true),
    Kernel.isAEHarmonic_const swapBoolKernel uniformBoolMeasure 1,
    not_isAEHarmonic_swapBoolKernel_indicator_true⟩

/-- Nontrivial positive and negative separation witness for `IsAEAbsorbing` on `Bool`. -/
theorem exists_nontrivial_isAEAbsorbing_and_not_isAEAbsorbing :
    ∃ (ν : Measure Bool) (κ₁ κ₂ : Kernel Bool Bool) (B : Set Bool),
      Nontrivial Bool ∧ IsProbabilityMeasure ν ∧ IsMarkovKernel κ₁ ∧ IsMarkovKernel κ₂ ∧
        κ₁.Invariant ν ∧ κ₂.Invariant ν ∧ MeasurableSet B ∧ ν B ≠ 0 ∧ ν B ≠ 1 ∧
        κ₁.IsAEAbsorbing ν B ∧ ¬ κ₂.IsAEAbsorbing ν B :=
  ⟨uniformBoolMeasure, Kernel.id, swapBoolKernel, {true}, inferInstance, inferInstance,
    inferInstance, inferInstance, invariant_id_uniformBoolMeasure,
    invariant_swapBoolKernel_uniformBoolMeasure, measurableSet_singleton true,
    (uniformBoolMeasure_singleton_ne_zero_and_ne_one true).1,
    (uniformBoolMeasure_singleton_ne_zero_and_ne_one true).2,
    isAEAbsorbing_id_uniformBoolMeasure_singleton_true, fun habs ↦
      not_isAEHarmonic_swapBoolKernel_indicator_true
        (Kernel.isAEAbsorbing_iff_isAEHarmonic_indicator.mp habs).2⟩
end BoolSeparation
end ProbabilityTheory
