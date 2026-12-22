module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Kullback–Leibler Contraction Coefficients, Strong Data Processing, and Doeblin Bounds

This module develops support-restricted and global Kullback–Leibler contraction coefficients
for Markov transition kernels, the strong data-processing inequality (SDPI) with its Dirac-input
pointwise specialization, the Doeblin minorization contraction upper bound on hereditarily
Lindelöf state spaces, and sharp `Bool` separation witnesses:

1. **Support-restricted and global KL contraction coefficients**:
   `InformationTheory.klContractionCoeffOn` and `InformationTheory.klContractionCoeff`, with
   nonnegativity, Markov upper bound `≤ 1`, subset monotonicity, and SDPI equivalence.
2. **Strong data-processing inequality and Dirac-input bound**:
   `InformationTheory.toReal_klDiv_comp_le_klContractionCoeffOn_mul`, closed-form Dirac relative
   entropy `InformationTheory.klDiv_dirac_left` and `InformationTheory.toReal_klDiv_dirac_left`,
   and the `T1Space` Dirac-input SDPI bound
   `InformationTheory.toReal_klDiv_apply_comp_le_klContractionCoeffOn_mul_log`.
3. **Doeblin minorization upper bound**:
   `InformationTheory.klContractionCoeffOn_le_one_sub_of_minorized` proving
   `klContractionCoeffOn S κ ≤ 1 - ε` whenever `ENNReal.ofReal ε • ν₀ ≤ κ x` for all `x ∈ S` on a
   hereditarily Lindelöf state space, via residual Markov kernel decomposition and joint convexity
   of relative entropy.
4. **Sharp separation witnesses**:
   exact evaluations `klContractionCoeff Kernel.id = 1` and
   `klContractionCoeff (Kernel.const X ν₀) = 0`, together with strict contraction
   `0 < klContractionCoeff κ < 1` on `Bool` for `ProbabilityTheory.resetMixtureKernel`.

## Main declarations

- `InformationTheory.klContractionCoeffOn`, `InformationTheory.klContractionCoeffOn_def`,
  `InformationTheory.klContractionCoeff`, `InformationTheory.klContractionCoeff_def`.
- `InformationTheory.klContractionCoeffOn_nonneg`, `InformationTheory.klContractionCoeff_nonneg`,
  `InformationTheory.klContractionCoeffOn_le_one`, `InformationTheory.klContractionCoeff_le_one`,
  `InformationTheory.klContractionCoeffOn_mono`, `InformationTheory.klContractionCoeffOn_le_iff`.
- `InformationTheory.toReal_klDiv_comp_le_klContractionCoeffOn_mul`,
  `InformationTheory.toReal_klDiv_comp_le_klContractionCoeff_mul`,
  `InformationTheory.klDiv_dirac_left`, `InformationTheory.toReal_klDiv_dirac_left`,
  `InformationTheory.toReal_klDiv_apply_comp_le_klContractionCoeffOn_mul_log`,
  `InformationTheory.toReal_klDiv_apply_comp_le_klContractionCoeff_mul_log`.
- `InformationTheory.klContractionCoeffOn_le_one_sub_of_minorized`,
  `InformationTheory.klContractionCoeff_le_one_sub_of_minorized`.
- `InformationTheory.klContractionCoeffOn_const`, `InformationTheory.klContractionCoeff_const`,
  `InformationTheory.klContractionCoeff_id`, `InformationTheory.klContractionCoeff_id_bool`,
  `InformationTheory.klContractionCoeff_const_bool`,
  `InformationTheory.klContractionCoeff_resetMixtureKernel_le`,
  `InformationTheory.klContractionCoeff_resetMixtureKernel_bool_lt_one`,
  `InformationTheory.exists_bool_klContractionCoeff_pos_lt_one`.

## References

* Alex Dytso, Luca Barletta, Shlomo Shamai (Shitz), *Properties of the Support of the
  Capacity-Achieving Distribution of the Amplitude-Constrained Poisson Noise Channel*,
  arXiv:2104.14431 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Support-restricted and global KL contraction coefficients -/

section ContractionDefs

variable {X Y : Type*}

/-- **Support-restricted Kullback–Leibler contraction coefficient** $\eta_{\mathrm{KL}}(S, \kappa)$
of a transition kernel $\kappa : X \leadsto Y$ over probability measures supported in
$S \subseteq X$ with finite nonzero relative entropy. -/
noncomputable def klContractionCoeffOn [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (S : Set X) (κ : Kernel X Y) : ℝ :=
  sSup { r : ℝ | ∃ (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ.support ⊆ S ∧ ν.support ⊆ S ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ⊤ ∧
    r = (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal / (klDiv μ ν).toReal }

/-- Definitional unfolding of `klContractionCoeffOn`. -/
theorem klContractionCoeffOn_def [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (S : Set X) (κ : Kernel X Y) :
    klContractionCoeffOn S κ =
      sSup { r : ℝ | ∃ (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ.support ⊆ S ∧ ν.support ⊆ S ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ⊤ ∧
        r = (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal / (klDiv μ ν).toReal } := rfl

/-- **Global Kullback–Leibler contraction coefficient** $\eta_{\mathrm{KL}}(\kappa) =
\eta_{\mathrm{KL}}(X, \kappa)$ of a transition kernel $\kappa : X \leadsto Y$. -/
noncomputable def klContractionCoeff [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) : ℝ :=
  klContractionCoeffOn Set.univ κ

/-- Definitional unfolding of `klContractionCoeff` as `klContractionCoeffOn Set.univ κ`. -/
theorem klContractionCoeff_def [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) :
    klContractionCoeff κ = klContractionCoeffOn Set.univ κ := rfl

@[simp, grind =]
theorem klContractionCoeffOn_univ [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) :
    klContractionCoeffOn Set.univ κ = klContractionCoeff κ := rfl

@[simp, grind =]
theorem klContractionCoeffOn_empty [TopologicalSpace X] [HereditarilyLindelofSpace X]
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) :
    klContractionCoeffOn ∅ κ = 0 := by
  rw [klContractionCoeffOn_def]
  have hemp : { r : ℝ | ∃ (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support ⊆ ∅ ∧ ν.support ⊆ ∅ ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ⊤ ∧
      r = (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal / (klDiv μ ν).toReal } = ∅ := by
    ext r
    simp only [mem_ofPred_eq, subset_empty_iff, Measure.support_eq_empty_iff, mem_empty_iff_false,
      iff_false, not_exists, not_and]
    rintro μ _ hμ _ h0
    have : IsProbabilityMeasure μ := hμ
    exact (NeZero.ne μ h0).elim
  rw [hemp, Real.sSup_empty]

/-- The support-restricted KL contraction coefficient `klContractionCoeffOn S κ` is nonnegative. -/
theorem klContractionCoeffOn_nonneg [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (S : Set X) (κ : Kernel X Y) :
    0 ≤ klContractionCoeffOn S κ := by
  rw [klContractionCoeffOn_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨μ, ν, _, _, _, _, _, _, rfl⟩
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The global KL contraction coefficient `klContractionCoeff κ` is nonnegative. -/
theorem klContractionCoeff_nonneg [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) :
    0 ≤ klContractionCoeff κ :=
  klContractionCoeffOn_nonneg Set.univ κ

private lemma klContractionRatioSet_le_one [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (S : Set X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∀ r ∈ { r : ℝ | ∃ (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support ⊆ S ∧ ν.support ⊆ S ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ⊤ ∧
      r = (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal / (klDiv μ ν).toReal }, r ≤ 1 := by
  rintro r ⟨μ, ν, hμ, hν, _, _, hpos, hfin, rfl⟩
  have hd_pos : 0 < (klDiv μ ν).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [div_le_one hd_pos]
  exact ENNReal.toReal_mono hfin (klDiv_comp_right_le μ ν κ)

private lemma bddAbove_klContractionRatioSet [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (S : Set X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    BddAbove { r : ℝ | ∃ (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support ⊆ S ∧ ν.support ⊆ S ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ⊤ ∧
      r = (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal / (klDiv μ ν).toReal } :=
  ⟨1, klContractionRatioSet_le_one S κ⟩

/-- For any Markov kernel $\kappa$, the support-restricted KL contraction coefficient satisfies
$\eta_{\mathrm{KL}}(S, \kappa) \le 1$. -/
theorem klContractionCoeffOn_le_one [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (S : Set X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    klContractionCoeffOn S κ ≤ 1 := by
  rw [klContractionCoeffOn_def]
  exact Real.sSup_le (klContractionRatioSet_le_one S κ) zero_le_one

/-- For any Markov kernel $\kappa$, the global KL contraction coefficient satisfies
$\eta_{\mathrm{KL}}(\kappa) \le 1$. -/
theorem klContractionCoeff_le_one [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    klContractionCoeff κ ≤ 1 :=
  klContractionCoeffOn_le_one Set.univ κ

/-- **Subset monotonicity of `klContractionCoeffOn`**: for a Markov kernel $\kappa$ and subsets
$S \subseteq T \subseteq X$, $\eta_{\mathrm{KL}}(S, \kappa) \le \eta_{\mathrm{KL}}(T, \kappa)$. -/
theorem klContractionCoeffOn_mono [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {S T : Set X} (hST : S ⊆ T) (κ : Kernel X Y) [IsMarkovKernel κ] :
    klContractionCoeffOn S κ ≤ klContractionCoeffOn T κ := by
  set AS := { r : ℝ | ∃ (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ.support ⊆ S ∧ ν.support ⊆ S ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ⊤ ∧
    r = (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal / (klDiv μ ν).toReal }
  set AT := { r : ℝ | ∃ (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ.support ⊆ T ∧ ν.support ⊆ T ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ⊤ ∧
    r = (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal / (klDiv μ ν).toReal }
  change sSup AS ≤ sSup AT
  rcases AS.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact klContractionCoeffOn_nonneg T κ
  · refine csSup_le_csSup (bddAbove_klContractionRatioSet T κ) hne ?_
    rintro r ⟨μ, ν, hμ, hν, hμS, hνS, hpos, hfin, hr⟩
    exact ⟨μ, ν, hμ, hν, hμS.trans hST, hνS.trans hST, hpos, hfin, hr⟩

/-- Support-restricted KL contraction never exceeds global KL contraction for a Markov kernel. -/
theorem klContractionCoeffOn_le_klContractionCoeff [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (S : Set X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    klContractionCoeffOn S κ ≤ klContractionCoeff κ :=
  klContractionCoeffOn_mono (subset_univ S) κ

end ContractionDefs

/-! ### Strong data-processing inequality and Dirac-input specialization -/

section StrongDataProcessing

variable {X Y : Type*}

/-- **Strong data-processing inequality (SDPI)** on a support subset $S \subseteq X$: for any
Markov kernel $\kappa : X \leadsto Y$ and probability measures $\mu, \nu$ on $X$ with
$\mathrm{supp}(\mu) \subseteq S$, $\mathrm{supp}(\nu) \subseteq S$, and $D(\mu \Vert \nu) \ne \top$,
$(D(\kappa \circ_m \mu \Vert \kappa \circ_m \nu))_{\mathbb{R}} \le
\eta_{\mathrm{KL}}(S, \kappa)\,(D(\mu \Vert \nu))_{\mathbb{R}}$. -/
theorem toReal_klDiv_comp_le_klContractionCoeffOn_mul [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (S : Set X) (κ : Kernel X Y) [IsMarkovKernel κ] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ.support ⊆ S) (hν : ν.support ⊆ S)
    (hfin : klDiv μ ν ≠ ⊤) :
    (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal ≤ klContractionCoeffOn S κ * (klDiv μ ν).toReal := by
  rcases eq_or_ne (klDiv μ ν) 0 with hzero | hne
  · have hcomp0 : klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) = 0 :=
      nonpos_iff_eq_zero.1 ((klDiv_comp_right_le μ ν κ).trans_eq hzero)
    simp [hzero, hcomp0]
  · have hpos : 0 < klDiv μ ν := pos_iff_ne_zero.2 hne
    have hd_pos : 0 < (klDiv μ ν).toReal := ENNReal.toReal_pos hne hfin
    rw [← div_le_iff₀ hd_pos, klContractionCoeffOn_def]
    exact le_csSup (bddAbove_klContractionRatioSet S κ)
      ⟨μ, ν, ‹_›, ‹_›, hμ, hν, hpos, hfin, rfl⟩

/-- **Global strong data-processing inequality** for any Markov kernel $\kappa : X \leadsto Y$ and
probability measures $\mu, \nu$ on $X$ with $D(\mu \Vert \nu) \ne \top$. -/
theorem toReal_klDiv_comp_le_klContractionCoeff_mul [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ⊤) :
    (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal ≤ klContractionCoeff κ * (klDiv μ ν).toReal :=
  toReal_klDiv_comp_le_klContractionCoeffOn_mul Set.univ κ μ ν (subset_univ _) (subset_univ _) hfin

/-- **Variational characterization of `klContractionCoeffOn`**: for a Markov kernel $\kappa$ and
$c \ge 0$, $\eta_{\mathrm{KL}}(S, \kappa) \le c$ holds if and only if
$(D(\kappa \circ_m \mu \Vert \kappa \circ_m \nu))_{\mathbb{R}} \le
c\,(D(\mu \Vert \nu))_{\mathbb{R}}$ for all probability measures $\mu, \nu$ supported in $S$ with
$D(\mu \Vert \nu) \ne \top$. -/
theorem klContractionCoeffOn_le_iff [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (S : Set X) (κ : Kernel X Y) [IsMarkovKernel κ] {c : ℝ} (hc : 0 ≤ c) :
    klContractionCoeffOn S κ ≤ c ↔
      ∀ (μ ν : Measure X), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ.support ⊆ S → ν.support ⊆ S → klDiv μ ν ≠ ⊤ →
        (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal ≤ c * (klDiv μ ν).toReal := by
  refine ⟨fun hle μ ν hμ hν hμS hνS hfin ↦ ?_, fun h ↦ ?_⟩
  · exact (toReal_klDiv_comp_le_klContractionCoeffOn_mul S κ μ ν hμS hνS hfin).trans
      (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg)
  · rw [klContractionCoeffOn_def]
    refine Real.sSup_le ?_ hc
    rintro r ⟨μ, ν, hμ, hν, hμS, hνS, hpos, hfin, rfl⟩
    rw [div_le_iff₀ (ENNReal.toReal_pos hpos.ne' hfin)]
    exact h μ ν hμ hν hμS hνS hfin

/-- **Variational characterization of `klContractionCoeff`** for a Markov kernel $\kappa$ and
$c \ge 0$. -/
theorem klContractionCoeff_le_iff [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] {c : ℝ} (hc : 0 ≤ c) :
    klContractionCoeff κ ≤ c ↔
      ∀ (μ ν : Measure X), IsProbabilityMeasure μ → IsProbabilityMeasure ν → klDiv μ ν ≠ ⊤ →
        (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal ≤ c * (klDiv μ ν).toReal := by
  rw [klContractionCoeff_def, klContractionCoeffOn_le_iff Set.univ κ hc]
  simp only [subset_univ, true_imp_iff]

/-- **Closed-form Kullback–Leibler divergence from a Dirac point mass**: on a measurable singleton
space, for any probability measure $\nu$ with $\nu_{\mathbb{R}}(\{x\}) > 0$,
$D(\delta_x \Vert \nu) = \mathrm{ofReal}(\log(1 / \nu_{\mathbb{R}}(\{x\})))$. -/
theorem klDiv_dirac_left [MeasurableSpace X] [MeasurableSingletonClass X] (x : X)
    (ν : Measure X) [IsProbabilityMeasure ν] (hx : 0 < ν.real {x}) :
    klDiv (Measure.dirac x) ν = ENNReal.ofReal (Real.log (1 / ν.real {x})) := by
  have hνx0 : ν {x} ≠ 0 := fun h0 ↦ hx.ne' (by simp [Measure.real, h0])
  have hac : Measure.dirac x ≪ ν := Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ by
    by_cases hxA : x ∈ A
    · exact absurd (measure_mono_null (singleton_subset_iff.2 hxA) hνA) hνx0
    · simp [Measure.dirac_apply' x hA, hxA]
  have hllr : llr (Measure.dirac x) ν x = Real.log (1 / ν.real {x}) := by
    rw [Measure.llr_eq_log_real_div_real_singleton (Measure.dirac x) ν x hνx0 (measure_ne_top ν _),
      show (Measure.dirac x).real {x} = 1 by
        simp [Measure.real, Measure.dirac_apply' x (measurableSet_singleton x)]]
  rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac,
    probReal_univ, probReal_univ, add_sub_cancel_right, hllr]

/-- **Real-valued Kullback–Leibler divergence from a Dirac point mass**: on a measurable singleton
space, for any probability measure $\nu$ with $\nu_{\mathbb{R}}(\{x\}) > 0$,
$(D(\delta_x \Vert \nu))_{\mathbb{R}} = \log(1 / \nu_{\mathbb{R}}(\{x\}))$. -/
theorem toReal_klDiv_dirac_left [MeasurableSpace X] [MeasurableSingletonClass X] (x : X)
    (ν : Measure X) [IsProbabilityMeasure ν] (hx : 0 < ν.real {x}) :
    (klDiv (Measure.dirac x) ν).toReal = Real.log (1 / ν.real {x}) := by
  have hle1 : ν.real {x} ≤ 1 :=
    (measureReal_mono (subset_univ {x})).trans_eq probReal_univ
  rw [klDiv_dirac_left x ν hx, ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div hx).2 hle1))]

private lemma support_dirac_subset_singleton [TopologicalSpace X] [T1Space X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) :
    (Measure.dirac x).support ⊆ {x} :=
  Measure.support_subset_of_isClosed isClosed_singleton <| by
    rw [mem_ae_iff, Measure.dirac_apply' x (measurableSet_singleton x).compl,
      indicator_of_notMem (by simp)]

/-- **Dirac-input strong data-processing inequality** on a `T1Space` with measurable singletons:
for $x \in S$, $\mathrm{supp}(\nu) \subseteq S$, and $\nu_{\mathbb{R}}(\{x\}) > 0$,
$(D(\kappa(x) \Vert \kappa \circ_m \nu))_{\mathbb{R}} \le
\eta_{\mathrm{KL}}(S, \kappa) \log(1 / \nu_{\mathbb{R}}(\{x\}))$. -/
theorem toReal_klDiv_apply_comp_le_klContractionCoeffOn_mul_log
    [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (S : Set X) (κ : Kernel X Y) [IsMarkovKernel κ] {x : X} (hxS : x ∈ S)
    (ν : Measure X) [IsProbabilityMeasure ν] (hν : ν.support ⊆ S) (hx : 0 < ν.real {x}) :
    (klDiv (κ x) (κ ∘ₘ ν)).toReal ≤ klContractionCoeffOn S κ * Real.log (1 / ν.real {x}) := by
  have hsupp : (Measure.dirac x).support ⊆ S :=
    (support_dirac_subset_singleton x).trans (singleton_subset_iff.2 hxS)
  have hfin : klDiv (Measure.dirac x) ν ≠ ⊤ := by
    rw [klDiv_dirac_left x ν hx]; exact ENNReal.ofReal_ne_top
  have hcomp : κ ∘ₘ Measure.dirac x = κ x := Measure.dirac_bind κ.measurable x
  simpa only [hcomp, toReal_klDiv_dirac_left x ν hx] using
    toReal_klDiv_comp_le_klContractionCoeffOn_mul S κ (Measure.dirac x) ν hsupp hν hfin

/-- **Global Dirac-input strong data-processing inequality** on a `T1Space` with measurable
singletons: for $\nu_{\mathbb{R}}(\{x\}) > 0$,
$(D(\kappa(x) \Vert \kappa \circ_m \nu))_{\mathbb{R}} \le
\eta_{\mathrm{KL}}(\kappa) \log(1 / \nu_{\mathbb{R}}(\{x\}))$. -/
theorem toReal_klDiv_apply_comp_le_klContractionCoeff_mul_log
    [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ] (x : X)
    (ν : Measure X) [IsProbabilityMeasure ν] (hx : 0 < ν.real {x}) :
    (klDiv (κ x) (κ ∘ₘ ν)).toReal ≤ klContractionCoeff κ * Real.log (1 / ν.real {x}) :=
  toReal_klDiv_apply_comp_le_klContractionCoeffOn_mul_log Set.univ κ (mem_univ x) ν
    (subset_univ _) hx

end StrongDataProcessing

/-! ### Doeblin minorization upper bound -/

section DoeblinMinorization

variable {X Y : Type*}

private lemma eq_of_le_of_isProbabilityMeasure [MeasurableSpace Y] {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hle : μ ≤ ν) : μ = ν := by
  ext B hB
  refine le_antisymm (hle B) ?_
  have h1 : μ B + μ Bᶜ = 1 := by rw [measure_add_measure_compl hB, measure_univ]
  have h2 : ν B + ν Bᶜ = 1 := by rw [measure_add_measure_compl hB, measure_univ]
  have hBc : μ Bᶜ ≤ ν Bᶜ := hle Bᶜ
  have hB_fin : μ B ≠ ⊤ := measure_ne_top μ B
  have hBc_fin : μ Bᶜ ≠ ⊤ := measure_ne_top μ Bᶜ
  have hνBc_fin : ν Bᶜ ≠ ⊤ := measure_ne_top ν Bᶜ
  calc ν B = 1 - ν Bᶜ := by rw [← h2, ENNReal.add_sub_cancel_right hνBc_fin]
    _ ≤ 1 - μ Bᶜ := tsub_le_tsub_left hBc 1
    _ = μ B := by rw [← h1, ENNReal.add_sub_cancel_right hBc_fin]

/-- **Doeblin minorization upper bound on `klContractionCoeffOn`**: on a hereditarily Lindelöf
measurable space $X$, if $S \subseteq X$ is measurable, $\kappa : X \leadsto Y$ is a Markov kernel,
$\nu_0$ is a probability measure on $Y$, and $0 \le \varepsilon \le 1$ satisfies
$\varepsilon \nu_0 \le \kappa(x)$ for every $x \in S$, then
$\eta_{\mathrm{KL}}(S, \kappa) \le 1 - \varepsilon$. -/
theorem klContractionCoeffOn_le_one_sub_of_minorized
    [TopologicalSpace X] [HereditarilyLindelofSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {S : Set X} (hS : MeasurableSet S) (κ : Kernel X Y) [IsMarkovKernel κ]
    (ν₀ : Measure Y) [IsProbabilityMeasure ν₀] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hle : ∀ x ∈ S, ENNReal.ofReal ε • ν₀ ≤ κ x) :
    klContractionCoeffOn S κ ≤ 1 - ε := by
  classical
  rw [klContractionCoeffOn_le_iff S κ (sub_nonneg.2 hε₁)]
  intro μ ν hμ hν hμS hνS hfin
  have hnull : ∀ (ρ : Measure X), ρ.support ⊆ S → ρ Sᶜ = 0 := fun ρ hρ ↦
    measure_mono_null (compl_subset_compl.2 hρ) Measure.measure_compl_support
  rcases hε₀.eq_or_lt with rfl | hε_pos
  · simpa using ENNReal.toReal_mono hfin (klDiv_comp_right_le μ ν κ)
  rcases hε₁.eq_or_lt with rfl | hε_lt
  · have hcomp_eq : ∀ (ρ : Measure X), IsProbabilityMeasure ρ → ρ Sᶜ = 0 → κ ∘ₘ ρ = ν₀ := by
      intro ρ hρ hρS
      have hae : ∀ᵐ x ∂ρ, κ x = Kernel.const X ν₀ x := by
        rw [ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hρS
        intro hxS
        apply hx
        have hle1 : ν₀ ≤ κ x := by simpa using hle x hxS
        simpa using (eq_of_le_of_isProbabilityMeasure hle1).symm
      rw [Measure.comp_congr hae]
      ext B hB
      simp [hρ.measure_univ]
    rw [hcomp_eq μ hμ (hnull μ hμS), hcomp_eq ν hν (hnull ν hνS), klDiv_self,
      ENNReal.toReal_zero, sub_self, zero_mul]
  · set c : ℝ≥0∞ := ENNReal.ofReal (1 - ε)
    have hc_pos : 0 < 1 - ε := sub_pos.2 hε_lt
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
    have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsum_one : ENNReal.ofReal ε + c = 1 := by
      rw [← ENNReal.ofReal_add hε₀ hc_pos.le, add_sub_cancel, ENNReal.ofReal_one]
    have hone_sub : (1 : ℝ≥0∞) - ENNReal.ofReal ε = c := by
      rw [← hsum_one, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    let a : ℝ≥0 := Real.toNNReal ε
    let b : ℝ≥0 := Real.toNNReal (1 - ε)
    have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal ε := rfl
    have hb_coe : (b : ℝ≥0∞) = c := rfl
    have hab : a + b = 1 := by
      ext
      simp [a, b, Real.coe_toNNReal _ hε₀, Real.coe_toNNReal _ hc_pos.le]
    let κ'Fun : X → Measure Y := fun x ↦
      if x ∈ S then c⁻¹ • (κ x - ENNReal.ofReal ε • ν₀) else ν₀
    have hκ'_apply : ∀ {x : X} (hx : x ∈ S) {B : Set Y} (hB : MeasurableSet B),
        κ'Fun x B = c⁻¹ * (κ x B - ENNReal.ofReal ε * ν₀ B) := by
      intro x hx B hB
      have hfin_smul : IsFiniteMeasure (ENNReal.ofReal ε • ν₀) := by
        rw [← ha_coe, Measure.coe_nnreal_smul]; infer_instance
      simp only [κ'Fun, hx, ↓reduceIte, _root_.smul_apply, smul_eq_mul,
        Measure.sub_apply hB (hle x hx)]
    have hκ'_meas : Measurable κ'Fun := by
      refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
      have heq : (fun x ↦ κ'Fun x B) =
          S.piecewise (fun x ↦ c⁻¹ * (κ x B - ENNReal.ofReal ε * ν₀ B)) (fun _ ↦ ν₀ B) := by
        ext x
        by_cases hx : x ∈ S
        · rw [piecewise_eq_of_mem _ _ _ hx, hκ'_apply hx hB]
        · simp [κ'Fun, hx]
      rw [heq]
      exact Measurable.piecewise hS
        (measurable_const.mul ((κ.measurable_coe hB).sub measurable_const)) measurable_const
    let κ' : Kernel X Y := ⟨κ'Fun, hκ'_meas⟩
    have hκ'_markov : IsMarkovKernel κ' := by
      refine ⟨fun x ↦ ⟨?_⟩⟩
      change κ'Fun x Set.univ = 1
      by_cases hx : x ∈ S
      · rw [hκ'_apply hx MeasurableSet.univ, measure_univ, measure_univ, mul_one, hone_sub,
          ENNReal.inv_mul_cancel hc0 hc_top]
      · simp [κ'Fun, hx]
    have hdecomp : ∀ (ρ : Measure X), IsProbabilityMeasure ρ → ρ Sᶜ = 0 →
        κ ∘ₘ ρ = a • ν₀ + b • (κ' ∘ₘ ρ) := by
      intro ρ hρ hρS
      ext B hB
      rw [Measure.bind_apply hB κ.aemeasurable, _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
        ha_coe, hb_coe, Measure.bind_apply hB κ'.aemeasurable]
      have hae : ∀ᵐ x ∂ρ, κ x B = ENNReal.ofReal ε * ν₀ B + c * κ' x B := by
        rw [ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hρS
        intro hxS
        apply hx
        change κ x B = ENNReal.ofReal ε * ν₀ B + c * κ'Fun x B
        rw [hκ'_apply hxS hB, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul, add_comm,
          tsub_add_cancel_of_le (by simpa using hle x hxS B)]
      rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
        hρ.measure_univ, mul_one, lintegral_const_mul _ (κ'.measurable_coe hB)]
    rw [hdecomp μ hμ (hnull μ hμS), hdecomp ν hν (hnull ν hνS)]
    have hkl : klDiv (a • ν₀ + b • (κ' ∘ₘ μ)) (a • ν₀ + b • (κ' ∘ₘ ν)) ≤ b * klDiv μ ν :=
      calc klDiv (a • ν₀ + b • (κ' ∘ₘ μ)) (a • ν₀ + b • (κ' ∘ₘ ν))
          ≤ a * klDiv ν₀ ν₀ + b * klDiv (κ' ∘ₘ μ) (κ' ∘ₘ ν) :=
            klDiv_smul_add_smul_le_add hab
        _ = b * klDiv (κ' ∘ₘ μ) (κ' ∘ₘ ν) := by rw [klDiv_self, mul_zero, zero_add]
        _ ≤ b * klDiv μ ν := by gcongr; exact klDiv_comp_right_le μ ν κ'
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hkl
    simpa [ENNReal.toReal_mul, b, Real.coe_toNNReal _ hc_pos.le] using htr

/-- **Global Doeblin minorization upper bound on `klContractionCoeff`**: on a hereditarily Lindelöf
measurable space $X$, if $\kappa : X \leadsto Y$ is a Markov kernel, $\nu_0$ is a probability
measure on $Y$, and $0 \le \varepsilon \le 1$ satisfies $\varepsilon \nu_0 \le \kappa(x)$ for every
$x \in X$, then $\eta_{\mathrm{KL}}(\kappa) \le 1 - \varepsilon$. -/
theorem klContractionCoeff_le_one_sub_of_minorized
    [TopologicalSpace X] [HereditarilyLindelofSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (ν₀ : Measure Y) [IsProbabilityMeasure ν₀]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hle : ∀ x : X, ENNReal.ofReal ε • ν₀ ≤ κ x) :
    klContractionCoeff κ ≤ 1 - ε :=
  klContractionCoeffOn_le_one_sub_of_minorized MeasurableSet.univ κ ν₀ hε₀ hε₁ fun x _ ↦ hle x

end DoeblinMinorization

/-! ### Exact kernel evaluations and `Bool` contraction witnesses -/

section Witnesses

variable {X Y : Type*}

/-- Every constant kernel `Kernel.const X ν₀` with `σ`-finite target measure `ν₀` has zero
support-restricted KL contraction coefficient on any subset $S \subseteq X$. -/
@[simp]
theorem klContractionCoeffOn_const [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (S : Set X) (ν₀ : Measure Y) [SigmaFinite ν₀] :
    klContractionCoeffOn S (Kernel.const X ν₀) = 0 := by
  refine le_antisymm ?_ (klContractionCoeffOn_nonneg S (Kernel.const X ν₀))
  rw [klContractionCoeffOn_def]
  refine Real.sSup_nonpos ?_
  rintro r ⟨μ, ν, hμ, hν, _, _, _, _, rfl⟩
  have hcomp : ∀ (ρ : Measure X), IsProbabilityMeasure ρ → Kernel.const X ν₀ ∘ₘ ρ = ν₀ := by
    intro ρ hρ
    ext B hB
    simp [hρ.measure_univ]
  simp [hcomp μ hμ, hcomp ν hν]

/-- Every constant kernel `Kernel.const X ν₀` with `σ`-finite target measure `ν₀` has zero global
KL contraction coefficient. -/
@[simp]
theorem klContractionCoeff_const [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (ν₀ : Measure Y) [SigmaFinite ν₀] :
    klContractionCoeff (Kernel.const X ν₀) = 0 :=
  klContractionCoeffOn_const Set.univ ν₀

private lemma isProbabilityMeasure_midpoint_dirac [MeasurableSpace X] (x y : X) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) :=
  ⟨by rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, measure_univ,
        ← add_smul, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num, one_smul]⟩

/-- On any nontrivial space with measurable singletons, the identity kernel `Kernel.id` has global
KL contraction coefficient equal to `1`. -/
@[simp]
theorem klContractionCoeff_id [TopologicalSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Nontrivial X] :
    klContractionCoeff (Kernel.id : Kernel X X) = 1 := by
  refine le_antisymm (klContractionCoeff_le_one Kernel.id) ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let μ : Measure X := Measure.dirac x
  let ν : Measure X := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_midpoint_dirac x y
  have hkl : klDiv μ ν = ENNReal.ofReal (Real.log 2) := klDiv_dirac_midpoint_of_ne hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < klDiv μ ν := by rw [hkl, ENNReal.ofReal_pos]; exact hlog2
  have hfin : klDiv μ ν ≠ ⊤ := by rw [hkl]; exact ENNReal.ofReal_ne_top
  rw [klContractionCoeff_def, klContractionCoeffOn_def]
  refine le_csSup (bddAbove_klContractionRatioSet Set.univ Kernel.id) ?_
  refine ⟨μ, ν, inferInstance, hν_prob, subset_univ _, subset_univ _, hpos, hfin, ?_⟩
  rw [Measure.id_comp, Measure.id_comp, div_self (ENNReal.toReal_pos hpos.ne' hfin).ne']

/-- On `Bool`, the identity Markov kernel has KL contraction coefficient `1`. -/
theorem klContractionCoeff_id_bool :
    klContractionCoeff (Kernel.id : Kernel Bool Bool) = 1 :=
  klContractionCoeff_id

/-- On `Bool`, any constant probability kernel `Kernel.const Bool ν₀` has KL contraction
coefficient `0`. -/
theorem klContractionCoeff_const_bool (ν₀ : Measure Bool) [IsProbabilityMeasure ν₀] :
    klContractionCoeff (Kernel.const Bool ν₀) = 0 :=
  klContractionCoeff_const ν₀

/-- On a hereditarily Lindelöf space, `ProbabilityTheory.resetMixtureKernel ε ν₀` (`0 ≤ ε ≤ 1`)
has global KL contraction coefficient at most `1 - ε`. -/
theorem klContractionCoeff_resetMixtureKernel_le [TopologicalSpace X] [HereditarilyLindelofSpace X]
    [MeasurableSpace X] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (ν₀ : Measure X)
    [IsProbabilityMeasure ν₀] :
    klContractionCoeff (resetMixtureKernel ε ν₀) ≤ 1 - ε := by
  have : IsMarkovKernel (resetMixtureKernel ε ν₀) :=
    isMarkovKernel_resetMixtureKernel hε₀ hε₁ ν₀
  exact klContractionCoeff_le_one_sub_of_minorized (resetMixtureKernel ε ν₀) ν₀ hε₀ hε₁
    fun x ↦ Measure.le_iff.2 fun B _ ↦ by rw [resetMixtureKernel_apply']; exact le_add_self

/-- On `Bool`, for every reset weight `0 < ε ≤ 1` and probability measure `ν₀`, the reset-mixture
Markov kernel has KL contraction coefficient strictly less than `1`. -/
theorem klContractionCoeff_resetMixtureKernel_bool_lt_one {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (ν₀ : Measure Bool) [IsProbabilityMeasure ν₀] :
    klContractionCoeff (resetMixtureKernel ε ν₀) < 1 :=
  (klContractionCoeff_resetMixtureKernel_le hε₀.le hε₁ ν₀).trans_lt (sub_lt_self 1 hε₀)

/-- Non-degenerate `Bool` witness: at reset probability `ε = 1 / 2` against the uniform measure on
`Bool`, `resetMixtureKernel (1 / 2) ν₀` is a Markov kernel whose KL contraction coefficient lies
strictly in `(0, 1)` (`0 < klContractionCoeff κ` and `klContractionCoeff κ ≤ 1 / 2 < 1`). -/
theorem exists_bool_klContractionCoeff_pos_lt_one :
    ∃ (ν₀ : Measure Bool), IsProbabilityMeasure ν₀ ∧
      IsMarkovKernel (resetMixtureKernel (1 / 2) ν₀) ∧
      0 < klContractionCoeff (resetMixtureKernel (1 / 2) ν₀) ∧
      klContractionCoeff (resetMixtureKernel (1 / 2) ν₀) < 1 := by
  let ν₀ : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
  have hν₀_prob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_midpoint_dirac false true
  have hκ_markov : IsMarkovKernel (resetMixtureKernel (1 / 2) ν₀) :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) ν₀
  refine ⟨ν₀, hν₀_prob, hκ_markov, ?_,
    klContractionCoeff_resetMixtureKernel_bool_lt_one (by norm_num) (by norm_num) ν₀⟩
  let μ : Measure Bool := Measure.dirac false
  have hkl_μν : klDiv μ ν₀ = ENNReal.ofReal (Real.log 2) :=
    klDiv_dirac_midpoint_of_ne Bool.false_ne_true
  have hpos_in : 0 < klDiv μ ν₀ := by
    rw [hkl_μν, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num)
  have hfin_in : klDiv μ ν₀ ≠ ⊤ := by rw [hkl_μν]; exact ENNReal.ofReal_ne_top
  set κ := resetMixtureKernel (1 / 2) ν₀
  have hcomp_μ : κ ∘ₘ μ = κ false := Measure.dirac_bind κ.measurable false
  have hcomp_ν : κ ∘ₘ ν₀ = ν₀ := invariant_resetMixtureKernel (by norm_num) (by norm_num) ν₀
  have hne_out : κ ∘ₘ μ ≠ κ ∘ₘ ν₀ := by
    rw [hcomp_μ, hcomp_ν]
    intro heq
    have hfalse := congrArg (fun m : Measure Bool ↦ m {false}) heq
    have hνf : ν₀ {false} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp [ν₀, Measure.dirac_apply' _ (measurableSet_singleton false)]
    rw [resetMixtureKernel_apply', Measure.dirac_apply' _ (measurableSet_singleton false),
      indicator_of_mem rfl, Pi.one_apply, mul_one, hνf,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show ENNReal.ofReal (1 / 2) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by
        rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal],
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj] at hfalse
    exact (by intro hc; have := congrArg NNReal.toReal hc; norm_num at this :
      (2⁻¹ + 2⁻¹ * 2⁻¹ : ℝ≥0) ≠ 2⁻¹) hfalse
  have hkl_out_ne : klDiv (κ ∘ₘ μ) (κ ∘ₘ ν₀) ≠ 0 := klDiv_eq_zero_iff.not.2 hne_out
  have hkl_out_fin : klDiv (κ ∘ₘ μ) (κ ∘ₘ ν₀) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_in (klDiv_comp_right_le μ ν₀ κ)
  have hratio_pos : 0 < (klDiv (κ ∘ₘ μ) (κ ∘ₘ ν₀)).toReal / (klDiv μ ν₀).toReal :=
    div_pos (ENNReal.toReal_pos hkl_out_ne hkl_out_fin) (ENNReal.toReal_pos hpos_in.ne' hfin_in)
  rw [klContractionCoeff_def, klContractionCoeffOn_def]
  exact hratio_pos.trans_le <| le_csSup (bddAbove_klContractionRatioSet Set.univ κ)
    ⟨μ, ν₀, inferInstance, hν₀_prob, subset_univ _, subset_univ _, hpos_in, hfin_in, rfl⟩

end Witnesses

end InformationTheory
