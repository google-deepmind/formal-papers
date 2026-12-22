module

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Process.StochasticInterval

/-!
# Global Existence and Pathwise Uniqueness for Globally Lipschitz Brownian SDE Systems

This module develops strong solution theory for finite-dimensional (`Fin d → ℝ`) autonomous
stochastic differential equation systems driven by a one-dimensional continuous filtered Brownian
motion `W`:
1. A bridge from `L²` Brownian Itô processes (`ProbabilityTheory.IsBrownianItoProcess`) to
   general continuous Brownian Itô processes (`ProbabilityTheory.IsItoProcess`), together with
   strong predictability of `TauCeti.Probability.IsFilteredPreBrownianReal.itoProcess`.
2. Globally Lipschitz (`ProbabilityTheory.IsLipschitzSDECoeff`) and uniformly bounded globally
   Lipschitz (`ProbabilityTheory.IsLipschitzBoundSDECoeff`) coefficient predicates, and strong
   solution predicates (`ProbabilityTheory.IsBrownianSDESystemSolution`).
3. Global strong existence
   (`ProbabilityTheory.exists_isBrownianSDESystemSolution_of_lipschitzBound`) via Picard iteration,
   Doob's `L²` maximal inequality, Borel–Cantelli uniform convergence on compact time horizons, and
   Itô-isometry `L²` convergence.
4. Global pathwise uniqueness up to indistinguishability
   (`ProbabilityTheory.isBrownianSDESystemSolution_indist_of_lipschitz`) and local uniqueness up to
   a stopping time (`ProbabilityTheory.isBrownianSDESystemSolution_stopped_indist_of_eqOn`).

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.isStronglyPredictable_itoProcess`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isItoProcess_itoProcess`
* `ProbabilityTheory.IsBrownianItoProcess.isItoProcess`
* `ProbabilityTheory.IsLipschitzSDECoeff`, `ProbabilityTheory.isLipschitzSDECoeff_iff`
* `ProbabilityTheory.IsLipschitzBoundSDECoeff`, `ProbabilityTheory.isLipschitzBoundSDECoeff_iff`,
  `ProbabilityTheory.IsLipschitzBoundSDECoeff.isLipschitzSDECoeff`
* `ProbabilityTheory.IsBrownianSDESystemSolution`,
  `ProbabilityTheory.isBrownianSDESystemSolution_iff`
* `ProbabilityTheory.exists_isBrownianSDESystemSolution_of_lipschitzBound`
* `ProbabilityTheory.isBrownianSDESystemSolution_indist_of_lipschitz`
* `ProbabilityTheory.isBrownianSDESystemSolution_stopped_indist_of_eqOn`

## References

* Jiaxun Li, Yanni Xiao, *Analysis of a stochastic SIR model with media effects*,
  arXiv:2309.08126 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Bridge from `IsBrownianItoProcess` to `IsItoProcess` -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section Bridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The canonical Brownian Itô process `hW.itoProcess X₀ b σ` is strongly `ℱ`-predictable
whenever `X₀` is `ℱ 0`-measurable, `b` is strongly `ℱ`-predictable, and `σ` is
`BrownianIntegrable`. -/
theorem isStronglyPredictable_itoProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ≥0 → Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hb : IsStronglyPredictable ℱ b)
    (hσ : BrownianIntegrable ℱ P σ) :
    IsStronglyPredictable ℱ (hW.itoProcess X₀ b σ) := by
  have hsa0 : StronglyAdapted ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω) :=
    fun t ↦ hX₀.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))
  have h0 : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω) :=
    hsa0.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
  have hA : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s, b s ω ∂(timeMeasure t)) := by
    have hconv : (fun t ω ↦ ∫ s, b s ω ∂(timeMeasure t)) =
        fun t ω ↦ ∫ s in Ioc 0 t, b s ω ∂nnvolume := by
      ext t ω; rw [timeMeasure_def, nnvolume_def]
    rw [hconv]
    exact isStronglyPredictable_integral_Ioc hb
  rw [hW.itoProcess_def]
  exact (h0.add hA).add (hW.isStronglyPredictable_itoIntegral hc hσ)

end Bridge

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory.IsBrownianItoProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
  {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ}

/-- Every strongly predictable `L²` Brownian Itô process `IsBrownianItoProcess hW X₀ b σ X` is a
continuous Brownian Itô process in the sense of `ProbabilityTheory.IsItoProcess ℱ W P X b σ`. -/
theorem isItoProcess (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hX : IsBrownianItoProcess hW X₀ b σ X) (hX_pred : IsStronglyPredictable ℱ X) :
    IsItoProcess ℱ W P X b σ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hb_loc := hX.brownianIntegrable_drift.locallyBrownianIntegrable
  have hσ_loc := hX.brownianIntegrable_diffusion.locallyBrownianIntegrable
  refine ⟨hW, hc, hX_pred, hX.ae_continuous, hX.brownianIntegrable_drift.isStronglyPredictable,
    hb_loc.ae_integrableOn, hσ_loc, ?_⟩
  have hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ∫ s in Ioc 0 t, b s ω ∂nnvolume) :=
    hb_loc.ae_integrableOn.mono fun _ hω ↦ continuous_integral_Ioc_of_forall_integrable hω
  have hR_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦
      X 0 ω + (∫ s in Ioc 0 t, b s ω ∂nnvolume) + hW.localItoIntegral σ t ω) := by
    filter_upwards [hA_cont, hW.ae_continuous_localItoIntegral hc hσ_loc] with _ hAω hMω
    exact (continuous_const.add hAω).add hMω
  rw [indist_iff_forall_ae_eq hX.ae_continuous hR_cont]
  intro t
  filter_upwards [hX.ae_eq_decomp t, hX.zero_ae_eq hc,
    (hW.localItoIntegral_eq_itoIntegral_indist hc hX.brownianIntegrable_diffusion).ae_eq_eval t]
    with ω hXt hX0 hloc
  have hX0' : X 0 ω = X₀ ω := hX0
  have hloc' : hW.localItoIntegral σ t ω = hW.itoIntegral σ t ω := hloc
  have htm : timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
    rw [timeMeasure_def, nnvolume_def]
  rw [htm] at hXt
  rw [hX0', hloc']
  exact hXt

end ProbabilityTheory.IsBrownianItoProcess

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The canonical `L²` Brownian Itô process `hW.itoProcess X₀ b σ` satisfies
`ProbabilityTheory.IsItoProcess ℱ W P (hW.itoProcess X₀ b σ) b σ`. -/
theorem isItoProcess_itoProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ≥0 → Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P)
    (hb : BrownianIntegrable ℱ P b) (hσ : BrownianIntegrable ℱ P σ) :
    IsItoProcess ℱ W P (hW.itoProcess X₀ b σ) b σ :=
  (hW.isBrownianItoProcess_itoProcess hc hX₀ hX₀₂ hb hσ).isItoProcess hc
    (hW.isStronglyPredictable_itoProcess hc hX₀ hb.isStronglyPredictable hσ)

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 2. Globally Lipschitz SDE Coefficients and System Solutions -/

namespace ProbabilityTheory

/-- Global `ℓ¹`-Lipschitz continuity for autonomous `d`-dimensional SDE drift and diffusion
coefficients `(b, σ)` with Lipschitz constant `L ≥ 0`. -/
def IsLipschitzSDECoeff {d : ℕ} (L : ℝ) (b σ : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  0 ≤ L ∧
    (∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|) ∧
    (∀ x y i, |σ x i - σ y i| ≤ L * ∑ j, |x j - y j|)

/-- Definitional `↔` characterization of `IsLipschitzSDECoeff`. -/
@[simp, grind =]
theorem isLipschitzSDECoeff_iff {d : ℕ} {L : ℝ} {b σ : (Fin d → ℝ) → Fin d → ℝ} :
    IsLipschitzSDECoeff L b σ ↔
      0 ≤ L ∧
        (∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|) ∧
        (∀ x y i, |σ x i - σ y i| ≤ L * ∑ j, |x j - y j|) :=
  Iff.rfl

/-- Global `ℓ¹`-Lipschitz continuity (`L ≥ 0`) together with uniform coordinatewise boundedness
(`M ≥ 0`) for autonomous `d`-dimensional SDE drift and diffusion coefficients `(b, σ)`. -/
def IsLipschitzBoundSDECoeff {d : ℕ} (L M : ℝ) (b σ : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  0 ≤ L ∧ 0 ≤ M ∧
    (∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|) ∧
    (∀ x y i, |σ x i - σ y i| ≤ L * ∑ j, |x j - y j|) ∧
    (∀ x i, |b x i| ≤ M) ∧
    (∀ x i, |σ x i| ≤ M)

/-- Definitional `↔` characterization of `IsLipschitzBoundSDECoeff`. -/
@[simp, grind =]
theorem isLipschitzBoundSDECoeff_iff {d : ℕ} {L M : ℝ} {b σ : (Fin d → ℝ) → Fin d → ℝ} :
    IsLipschitzBoundSDECoeff L M b σ ↔
      0 ≤ L ∧ 0 ≤ M ∧
        (∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|) ∧
        (∀ x y i, |σ x i - σ y i| ≤ L * ∑ j, |x j - y j|) ∧
        (∀ x i, |b x i| ≤ M) ∧
        (∀ x i, |σ x i| ≤ M) :=
  Iff.rfl

/-- Every globally Lipschitz uniformly bounded SDE coefficient pair is globally Lipschitz. -/
theorem IsLipschitzBoundSDECoeff.isLipschitzSDECoeff {d : ℕ} {L M : ℝ}
    {b σ : (Fin d → ℝ) → Fin d → ℝ} (h : IsLipschitzBoundSDECoeff L M b σ) :
    IsLipschitzSDECoeff L b σ :=
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- A `Fin d`-indexed family `X` of real processes is a strong `L²` Brownian SDE system solution
with initial condition `X₀`, drift `b`, and diffusion `σ` if every coordinate `X i` is an `L²`
Brownian Itô process with initial value `X₀ · i`, drift `b(X ·) i`, and diffusion `σ(X ·) i`. -/
def IsBrownianSDESystemSolution {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → Fin d → ℝ)
    (b σ : (Fin d → ℝ) → Fin d → ℝ) (X : Fin d → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ i : Fin d, IsBrownianItoProcess hW (fun ω ↦ X₀ ω i)
    (fun t ω ↦ b (fun j ↦ X j t ω) i) (fun t ω ↦ σ (fun j ↦ X j t ω) i) (X i)

/-- Definitional `↔` characterization of `IsBrownianSDESystemSolution`. -/
@[simp, grind =]
theorem isBrownianSDESystemSolution_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → Fin d → ℝ}
    {b σ : (Fin d → ℝ) → Fin d → ℝ} {X : Fin d → ℝ≥0 → Ω → ℝ} :
    IsBrownianSDESystemSolution hW X₀ b σ X ↔
      ∀ i : Fin d, IsBrownianItoProcess hW (fun ω ↦ X₀ ω i)
        (fun t ω ↦ b (fun j ↦ X j t ω) i) (fun t ω ↦ σ (fun j ↦ X j t ω) i) (X i) :=
  Iff.rfl

end ProbabilityTheory

/-! ### 3. Private Maximal-Inequality, Predictability, and Gronwall Helpers -/

section PrivateSDEHelpers

private lemma ae_timeMeasure_le' (t : ℝ≥0) : ∀ᵐ u ∂(timeMeasure t), u ≤ t := by
  rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2

private lemma sq_sum_fin_le {d : ℕ} (a : Fin d → ℝ) :
    (∑ j : Fin d, a j) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, a j ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ ↦ (1 : ℝ)) a
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

private def runningSup {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 t)

private lemma runningSup_nonneg {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun u ↦ Z u ω)) :
    0 ≤ runningSup Z t ω :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hc.abs).bddAbove
    ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)

private lemma abs_le_runningSup {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun u ↦ Z u ω)) (hs : s ≤ t) :
    |Z s ω| ≤ runningSup Z t ω :=
  le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩

private lemma runningSup_mono {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun u ↦ Z u ω)) (hst : s ≤ t) :
    runningSup Z s ω ≤ runningSup Z t ω :=
  csSup_le_csSup (isCompact_Icc.image hc.abs).bddAbove
    ⟨|Z 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right hst))

private lemma continuous_coord_of_lipschitz {d : ℕ} {f : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y i, |f x i - f y i| ≤ L * ∑ j, |x j - y j|) (i : Fin d) :
    Continuous (fun x ↦ f x i) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := L * (d : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hsum : ∑ j : Fin d, |y j - x j| ≤ (d : ℝ) * dist y x := by
    calc ∑ j : Fin d, |y j - x j|
        ≤ ∑ _ : Fin d, dist y x :=
          Finset.sum_le_sum fun j _ ↦ by simpa [Real.dist_eq] using dist_le_pi_dist y x j
      _ = (d : ℝ) * dist y x := by simp
  calc |f y i - f x i|
      ≤ L * ∑ j, |y j - x j| := hlip y x i
    _ ≤ L * ((d : ℝ) * dist y x) := mul_le_mul_of_nonneg_left hsum hL
    _ < M * (ε / M) := by
        have hle : L * ((d : ℝ) * dist y x) ≤ M * dist y x := by
          dsimp [M]; nlinarith [dist_nonneg (x := y) (y := x)]
        exact hle.trans_lt (mul_lt_mul_of_pos_left hy hM)
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma isStronglyPredictable_comp_pi {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {X : Fin d → ℝ≥0 → Ω → ℝ} (hX : ∀ j, IsStronglyPredictable ℱ (X j)) :
    IsStronglyPredictable ℱ (fun t ω ↦ f (fun j ↦ X j t ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hpi : Measurable (fun p : ℝ≥0 × Ω ↦ (fun j ↦ X j p.1 p.2)) :=
    Measurable.of_eval fun j ↦ (hX j).measurable
  exact (hf.measurable.comp hpi).stronglyMeasurable

private lemma brownianIntegrable_comp_pi_of_bdd {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hf : Continuous f) (hf_bdd : ∀ x, |f x| ≤ M)
    {X : Fin d → ℝ≥0 → Ω → ℝ} (hX : ∀ j, IsStronglyPredictable ℱ (X j)) :
    BrownianIntegrable ℱ P (fun t ω ↦ f (fun j ↦ X j t ω)) := by
  have hp := isStronglyPredictable_comp_pi hf hX
  refine ⟨hp, fun T ↦ ?_⟩
  have hfin : IsFiniteMeasure
      (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) := by
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    infer_instance
  exact MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable M
    (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)

private lemma runningSup_eq_iSup_rat_of_continuous {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hc : Continuous (fun r ↦ Z r ω)) (s : ℝ≥0) :
    runningSup Z s ω = ⨆ q : ℚ, if (q : ℝ).toNNReal ≤ s then |Z (q : ℝ).toNNReal ω| else 0 := by
  have hbdd :
      BddAbove (Set.range fun q : ℚ ↦
        if (q : ℝ).toNNReal ≤ s then |Z (q : ℝ).toNNReal ω| else 0) := by
    refine ⟨runningSup Z s ω, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only
    by_cases hqs : (q : ℝ).toNNReal ≤ s
    · rw [ite_eq_left hqs]; exact abs_le_runningSup hc hqs
    · rw [ite_eq_right hqs]; exact runningSup_nonneg hc
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|Z 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · refine le_ciSup_of_le hbdd (0 : ℚ) ?_
      dsimp only
      have h0s : ((0 : ℚ) : ℝ).toNNReal ≤ s := by simp
      rw [ite_eq_left h0s]; simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (hc.abs.continuousAt (x := u)) ε hε
      let a : ℝ := max 0 ((u : ℝ) - δ / 2)
      have hau : a < (u : ℝ) := by
        dsimp [a]; exact max_lt (NNReal.coe_pos.mpr hu0) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hau
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := (le_max_left 0 _).trans hq1.le
      have hq_coe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nn
      have hq'u : (q : ℝ).toNNReal ≤ u := by
        rw [← NNReal.coe_le_coe, hq_coe]; exact hq2.le
      have hdist : dist (q : ℝ).toNNReal u < δ := by
        rw [NNReal.dist_eq, hq_coe, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq2.le)]
        have : (u : ℝ) - δ / 2 ≤ (q : ℝ) := (le_max_right 0 _).trans hq1.le
        linarith
      have hclose := hδ_cont hdist
      rw [Real.dist_eq, abs_sub_comm] at hclose
      have hle_q' : |Z u ω| ≤ |Z (q : ℝ).toNNReal ω| + ε := by
        linarith [(le_abs_self _).trans hclose.le]
      have hsup_ge : |Z (q : ℝ).toNNReal ω| ≤
          ⨆ q : ℚ, if (q : ℝ).toNNReal ≤ s then |Z (q : ℝ).toNNReal ω| else 0 := by
        refine le_ciSup_of_le hbdd q ?_
        rw [ite_eq_left (hq'u.trans hu.2)]
      linarith
  · refine ciSup_le fun q ↦ ?_
    by_cases hqs : (q : ℝ).toNNReal ≤ s
    · rw [ite_eq_left hqs]; exact abs_le_runningSup hc hqs
    · rw [ite_eq_right hqs]; exact runningSup_nonneg hc

private lemma integrable_finset_sum_fin {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset (Fin d)) {f : Fin d → α → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun _ : α ↦ (0 : ℝ)) = 0 := rfl
      simp [h0]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih

private lemma integrable_finset_sum_univ {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin d → α → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    Integrable (fun x ↦ ∑ j : Fin d, f j x) μ :=
  integrable_finset_sum_fin Finset.univ hf

private lemma integral_finset_sum_fin {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset (Fin d)) {f : Fin d → α → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    ∫ x, (∑ j ∈ s, f j x) ∂μ = ∑ j ∈ s, ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a) (integrable_finset_sum_fin s hf), ih]

private lemma integral_finset_sum_univ {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin d → α → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    ∫ x, (∑ j : Fin d, f j x) ∂μ = ∑ j : Fin d, ∫ x, f j x ∂μ :=
  integral_finset_sum_fin Finset.univ hf

private lemma integral_prod_sum_sq_runningSup_eq {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {βZ γZ Z : Fin d → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ j, IsBrownianItoProcess hW 0 (βZ j) (γZ j) (Z j)) (t : ℝ≥0) :
    ∫ p, (∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2) ∂((timeMeasure t).prod P) =
      ∫ s in Set.Ioc (0 : ℝ) t, ∑ j : Fin d, ∫ ω, runningSup (Z j) s.toNNReal ω ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Zcan (j : Fin d) : ℝ≥0 → Ω → ℝ := hW.itoProcess 0 (βZ j) (γZ j)
  have hZcan_pred (j : Fin d) : IsStronglyPredictable ℱ (Zcan j) :=
    hW.isStronglyPredictable_itoProcess hc stronglyMeasurable_zero
      (hZ j).brownianIntegrable_drift.isStronglyPredictable (hZ j).brownianIntegrable_diffusion
  have hZcan_ito (j : Fin d) : IsBrownianItoProcess hW 0 (βZ j) (γZ j) (Zcan j) :=
    hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_zero MemLp.zero
      (hZ j).brownianIntegrable_drift (hZ j).brownianIntegrable_diffusion
  have hZ_ind (j : Fin d) : Z j ≡ᵐ[P] Zcan j := (hZ j).indist_itoProcess hc
  let Rrat (j : Fin d) (p : ℝ≥0 × Ω) : ℝ :=
    (⨆ q : ℚ, if (q : ℝ).toNNReal ≤ p.1 then |Zcan j (q : ℝ).toNNReal p.2| else 0) ^ 2
  have hRrat_meas (j : Fin d) : Measurable (Rrat j) := by
    refine (Measurable.iSup fun q : ℚ ↦ ?_).pow_const 2
    classical
    have hm1 : Measurable (fun p : ℝ≥0 × Ω ↦ |Zcan j (q : ℝ).toNNReal p.2|) :=
      (((hZcan_pred j).stronglyAdapted (q : ℝ).toNNReal).mono
        (ℱ.le (q : ℝ).toNNReal)).norm.measurable.comp measurable_snd
    exact hm1.ite (measurableSet_le measurable_const measurable_fst) measurable_const
  have hae_j (j : Fin d) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, runningSup (Z j) s ω ^ 2 = Rrat j (s, ω) := by
    filter_upwards [hZ_ind j, (hZcan_ito j).ae_continuous] with ω hind hcω s
    have hsup_eq : runningSup (Z j) s ω = runningSup (Zcan j) s ω := by
      dsimp only [runningSup]; congr 1 with x
      simp only [Set.mem_image, hind _]
    rw [hsup_eq, runningSup_eq_iSup_rat_of_continuous hcω s]
  have hdom_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, runningSup (Z j) t p.2 ^ 2)
      ((timeMeasure t).prod P) :=
    integrable_finset_sum_univ fun j ↦
      ((hZ j).memLp_sSup_abs_Icc hc t).integrable_sq.comp_snd (timeMeasure t)
  have hsum_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, Rrat j p) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hRrat_meas j
  have hae_prod :
      (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2) =ᵐ[(timeMeasure t).prod P]
        fun p ↦ ∑ j : Fin d, Rrat j p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hae_j)] with p hω
    exact Finset.sum_congr rfl fun j _ ↦ hω j p.1
  have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, Rrat j p)
      ((timeMeasure t).prod P) := by
    refine hdom_int.mono' hsum_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le' t),
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hae_j),
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun j ↦ (hZ j).ae_continuous)]
      with p hst hω hcZ
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hω' := hω j p.1
    dsimp only [Rrat] at hω'
    rw [← hω']
    exact pow_le_pow_left₀ (runningSup_nonneg (hcZ j)) (runningSup_mono (hcZ j) hst) 2
  rw [integral_congr_ae hae_prod, integral_prod _ hprod_int]
  have hs_eq (s : ℝ≥0) : ∫ ω, (∑ j : Fin d, Rrat j (s, ω)) ∂P =
      ∑ j : Fin d, ∫ ω, runningSup (Z j) s ω ^ 2 ∂P := by
    rw [integral_congr_ae ((ae_all_iff.mpr hae_j).mono fun ω hω ↦
      Finset.sum_congr rfl fun j _ ↦ (hω j s).symm)]
    exact integral_finset_sum_univ fun j ↦ ((hZ j).memLp_sSup_abs_Icc hc s).integrable_sq
  simp_rw [hs_eq]
  exact integral_timeMeasure_eq_setIntegral t _

private lemma sum_integral_sq_runningSup_le_of_lip_dom {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {U₀ : Fin d → Ω → ℝ} {β₁ γ₁ U β₂ γ₂ V βZ γZ Z : Fin d → ℝ≥0 → Ω → ℝ}
    (hU : ∀ i, IsBrownianItoProcess hW (U₀ i) (β₁ i) (γ₁ i) (U i))
    (hV : ∀ i, IsBrownianItoProcess hW (U₀ i) (β₂ i) (γ₂ i) (V i))
    (hZ : ∀ j, IsBrownianItoProcess hW 0 (βZ j) (γZ j) (Z j))
    {L : ℝ} {T : ℝ≥0}
    (hdom : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i : Fin d,
      |β₁ i s ω - β₂ i s ω| ≤ L * ∑ j, |Z j s ω| ∧
      |γ₁ i s ω - γ₂ i s ω| ≤ L * ∑ j, |Z j s ω|)
    {t : ℝ≥0} (htT : t ≤ T) :
    ∑ i : Fin d, ∫ ω, runningSup (U i - V i) t ω ^ 2 ∂P ≤
      (3 * (T : ℝ) + 12) * (d : ℝ) ^ 2 * L ^ 2 *
        ∫ s in Set.Ioc (0 : ℝ) t, ∑ j : Fin d, ∫ ω, runningSup (Z j) s.toNNReal ω ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μt := (timeMeasure t).prod P
  let g (p : ℝ≥0 × Ω) : ℝ := (d : ℝ) * L ^ 2 * ∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2
  have hg_int : Integrable g μt := by
    have hsum_int :
        Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2) μt := by
      let Zcan (j : Fin d) : ℝ≥0 → Ω → ℝ := hW.itoProcess 0 (βZ j) (γZ j)
      have hZcan_pred (j : Fin d) : IsStronglyPredictable ℱ (Zcan j) :=
        hW.isStronglyPredictable_itoProcess hc stronglyMeasurable_zero
          (hZ j).brownianIntegrable_drift.isStronglyPredictable (hZ j).brownianIntegrable_diffusion
      have hZcan_ito (j : Fin d) : IsBrownianItoProcess hW 0 (βZ j) (γZ j) (Zcan j) :=
        hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_zero MemLp.zero
          (hZ j).brownianIntegrable_drift (hZ j).brownianIntegrable_diffusion
      let Rrat (j : Fin d) (p : ℝ≥0 × Ω) : ℝ :=
        (⨆ q : ℚ, if (q : ℝ).toNNReal ≤ p.1 then |Zcan j (q : ℝ).toNNReal p.2| else 0) ^ 2
      have hRrat_meas (j : Fin d) : Measurable (Rrat j) := by
        refine (Measurable.iSup fun q : ℚ ↦ ?_).pow_const 2
        classical
        have hm1 : Measurable (fun p : ℝ≥0 × Ω ↦ |Zcan j (q : ℝ).toNNReal p.2|) :=
          (((hZcan_pred j).stronglyAdapted (q : ℝ).toNNReal).mono
            (ℱ.le (q : ℝ).toNNReal)).norm.measurable.comp measurable_snd
        exact hm1.ite (measurableSet_le measurable_const measurable_fst) measurable_const
      have hae_j (j : Fin d) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, runningSup (Z j) s ω ^ 2 = Rrat j (s, ω) := by
        filter_upwards [(hZ j).indist_itoProcess hc, (hZcan_ito j).ae_continuous] with ω hind hcω s
        have hsup_eq : runningSup (Z j) s ω = runningSup (Zcan j) s ω := by
          dsimp only [runningSup, Zcan]; congr 1 with x; simp only [Set.mem_image, hind _]
        rw [hsup_eq, runningSup_eq_iSup_rat_of_continuous hcω s]
      have hdom_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, runningSup (Z j) t p.2 ^ 2) μt :=
        integrable_finset_sum_univ fun j ↦
          ((hZ j).memLp_sSup_abs_Icc hc t).integrable_sq.comp_snd (timeMeasure t)
      have hae_prod : (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2) =ᵐ[μt]
          fun p ↦ ∑ j : Fin d, Rrat j p := by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hae_j)] with p hω
        exact Finset.sum_congr rfl fun j _ ↦ hω j p.1
      exact (hdom_int.mono'
        (Finset.measurable_sum Finset.univ fun j _ ↦ hRrat_meas j).aestronglyMeasurable
        (by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le' t),
            Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hae_j),
            Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun j ↦ (hZ j).ae_continuous)]
            with p hst hω hcZ
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hω' := hω j p.1
          dsimp only [Rrat] at hω'
          rw [← hω']
          exact pow_le_pow_left₀ (runningSup_nonneg (hcZ j)) (runningSup_mono (hcZ j) hst) 2)).congr
        hae_prod.symm
    exact hsum_int.const_mul _
  have hpoint_dom : ∀ᵐ p ∂μt, ∀ i : Fin d,
      (β₁ i p.1 p.2 - β₂ i p.1 p.2) ^ 2 ≤ g p ∧ (γ₁ i p.1 p.2 - γ₂ i p.1 p.2) ^ 2 ≤ g p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le' t),
      Measure.quasiMeasurePreserving_snd.ae hdom,
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun j ↦ (hZ j).ae_continuous)]
      with p hst hdomω hcZ i
    obtain ⟨hb_le, hγ_le⟩ := hdomω p.1 (hst.trans htT) i
    have hZ_sum : (∑ j : Fin d, |Z j p.1 p.2|) ^ 2 ≤
        (d : ℝ) * ∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2 := by
      refine (sq_sum_fin_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
      exact Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (abs_le_runningSup (hcZ j) le_rfl) 2
    have hbound : (L * ∑ j : Fin d, |Z j p.1 p.2|) ^ 2 ≤ g p := by
      dsimp only [g]
      calc (L * ∑ j : Fin d, |Z j p.1 p.2|) ^ 2
          = L ^ 2 * (∑ j : Fin d, |Z j p.1 p.2|) ^ 2 := by ring
        _ ≤ L ^ 2 * ((d : ℝ) * ∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2) :=
            mul_le_mul_of_nonneg_left hZ_sum (sq_nonneg L)
        _ = (d : ℝ) * L ^ 2 * ∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2 := by ring
    exact ⟨(sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hb_le 2).trans hbound),
      (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hγ_le 2).trans hbound)⟩
  have hi_le (i : Fin d) : ∫ ω, runningSup (U i - V i) t ω ^ 2 ∂P ≤
      (3 * (T : ℝ) + 12) * ∫ p, g p ∂μt := by
    have hdiff_raw := (hU i).sub hc (hV i)
    have hdiff : IsBrownianItoProcess hW (0 : Ω → ℝ) (β₁ i - β₂ i) (γ₁ i - γ₂ i) (U i - V i) := by
      simpa only [sub_self] using hdiff_raw
    have hmax := hdiff.integral_sq_sSup_abs_Icc_le hc t
    have hβ_int : Integrable (fun p : ℝ≥0 × Ω ↦ (β₁ i p.1 p.2 - β₂ i p.1 p.2) ^ 2) μt := by
      simpa [μt, Function.uncurry] using
        (((hU i).brownianIntegrable_drift.sub
          (hV i).brownianIntegrable_drift).memLp_timeMeasure t).integrable_sq
    have hγ_int : Integrable (fun p : ℝ≥0 × Ω ↦ (γ₁ i p.1 p.2 - γ₂ i p.1 p.2) ^ 2) μt := by
      simpa [μt, Function.uncurry] using
        (((hU i).brownianIntegrable_diffusion.sub
          (hV i).brownianIntegrable_diffusion).memLp_timeMeasure t).integrable_sq
    have hβ_le : ∫ p, (β₁ i p.1 p.2 - β₂ i p.1 p.2) ^ 2 ∂μt ≤ ∫ p, g p ∂μt :=
      integral_mono_ae hβ_int hg_int (hpoint_dom.mono fun _ h ↦ (h i).1)
    have hγ_le : ∫ p, (γ₁ i p.1 p.2 - γ₂ i p.1 p.2) ^ 2 ∂μt ≤ ∫ p, g p ∂μt :=
      integral_mono_ae hγ_int hg_int (hpoint_dom.mono fun _ h ↦ (h i).2)
    have hg_nonneg : 0 ≤ ∫ p, g p ∂μt :=
      integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have ht_le_T : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
    calc ∫ ω, runningSup (U i - V i) t ω ^ 2 ∂P
        ≤ 3 * ∫ ω, (0 : Ω → ℝ) ω ^ 2 ∂P +
            3 * (t : ℝ) * ∫ p, (β₁ i p.1 p.2 - β₂ i p.1 p.2) ^ 2 ∂μt +
            12 * ∫ p, (γ₁ i p.1 p.2 - γ₂ i p.1 p.2) ^ 2 ∂μt := hmax
      _ ≤ 3 * (t : ℝ) * ∫ p, g p ∂μt + 12 * ∫ p, g p ∂μt := by
          simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            integral_zero, mul_zero, zero_add]
          linarith [mul_le_mul_of_nonneg_left hβ_le (by positivity : 0 ≤ 3 * (t : ℝ)),
            mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ (12 : ℝ))]
      _ ≤ (3 * (T : ℝ) + 12) * ∫ p, g p ∂μt := by nlinarith
  calc ∑ i : Fin d, ∫ ω, runningSup (U i - V i) t ω ^ 2 ∂P
      ≤ ∑ _ : Fin d, ((3 * (T : ℝ) + 12) * ∫ p, g p ∂μt) := Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = (d : ℝ) * ((3 * (T : ℝ) + 12) *
          ((d : ℝ) * L ^ 2 * ∫ p, (∑ j : Fin d, runningSup (Z j) p.1 p.2 ^ 2) ∂μt)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g,
          integral_const_mul]
    _ = (3 * (T : ℝ) + 12) * (d : ℝ) ^ 2 * L ^ 2 *
          ∫ s in Set.Ioc (0 : ℝ) t, ∑ j : Fin d, ∫ ω, runningSup (Z j) s.toNNReal ω ^ 2 ∂P := by
        rw [integral_prod_sum_sq_runningSup_eq hc hZ t]; ring

private lemma summable_pow_div_factorial_real (r : ℝ) :
    Summable (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (2 * Nat.ceil |r| + 1)] with n hn
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hr_le : |r| ≤ (n : ℝ) / 2 := by
    have h1 : (Nat.ceil |r| : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
      have : 2 * Nat.ceil |r| ≤ n - 1 := by omega
      have hcast : ((2 * Nat.ceil |r| : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    linarith [Nat.le_ceil |r|]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_pow,
    abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos _)),
    abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos _)),
    pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc |r| ^ n * |r| / (((n : ℝ) + 1) * (n.factorial : ℝ))
      = (|r| / ((n : ℝ) + 1)) * (|r| ^ n / (n.factorial : ℝ)) := by field_simp
    _ ≤ (1 / 2) * (|r| ^ n / (n.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith

private lemma iterated_integral_bound {f : ℕ → ℝ → ℝ} {T C B : ℝ}
    (hC : 0 ≤ C)
    (hf_nonneg : ∀ n t, 0 ≤ t → 0 ≤ f n t)
    (hf0 : ∀ t ∈ Set.Icc 0 T, f 0 t ≤ B)
    (hstep : ∀ n, ∀ t ∈ Set.Icc 0 T, f (n + 1) t ≤ C * ∫ s in Set.Ioc 0 t, f n s) :
    ∀ n, ∀ t ∈ Set.Icc 0 T, f n t ≤ (C * t) ^ n / (n.factorial : ℝ) * B := by
  intro n
  induction n with
  | zero =>
      intro t ht
      simpa using hf0 t ht
  | succ n ih =>
      intro t ht
      have hrhs_int : IntegrableOn (fun s ↦ (C * s) ^ n / (n.factorial : ℝ) * B)
          (Set.Ioc 0 t) volume :=
        (((continuous_id.const_mul C).pow n).div_const _ |>.mul_const _).integrableOn_Ioc
      have hint_le : ∫ s in Set.Ioc 0 t, f n s ≤
          ∫ s in Set.Ioc 0 t, (C * s) ^ n / (n.factorial : ℝ) * B := by
        refine integral_mono_of_nonneg ?_ hrhs_int ?_
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hf_nonneg n s hs.1.le
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ih s ⟨hs.1.le, hs.2.trans ht.2⟩
      have heval : ∫ s in Set.Ioc 0 t, (C * s) ^ n / (n.factorial : ℝ) * B =
          (C ^ n * B / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
        have hpull : (fun s : ℝ ↦ (C * s) ^ n / (n.factorial : ℝ) * B) =
            fun s : ℝ ↦ (C ^ n * B / (n.factorial : ℝ)) * s ^ n := by
          ext s; rw [mul_pow]; ring
        rw [hpull, integral_const_mul, ← intervalIntegral.integral_of_le ht.1, integral_pow]
        simp
      calc f (n + 1) t
          ≤ C * ∫ s in Set.Ioc 0 t, f n s := hstep n t ht
        _ ≤ C * ∫ s in Set.Ioc 0 t, (C * s) ^ n / (n.factorial : ℝ) * B :=
            mul_le_mul_of_nonneg_left hint_le hC
        _ = C * ((C ^ n * B / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ))) := by
            rw [heval]
        _ = (C * t) ^ (n + 1) / ((n + 1).factorial : ℝ) * B := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ,
              pow_succ]
            field_simp

end PrivateSDEHelpers

/-! ### 4. Global Strong Existence by Picard Iteration -/

namespace ProbabilityTheory

private def picardSeq {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (X₀ : Ω → Fin d → ℝ) (b σ : (Fin d → ℝ) → Fin d → ℝ) : ℕ → Fin d → ℝ≥0 → Ω → ℝ
  | 0 => fun i _ ω ↦ X₀ ω i
  | n + 1 => fun i ↦
      hW.itoProcess (fun ω ↦ X₀ ω i)
        (fun t ω ↦ b (fun j ↦ picardSeq hW X₀ b σ n j t ω) i)
        (fun t ω ↦ σ (fun j ↦ picardSeq hW X₀ b σ n j t ω) i)

private lemma picardSeq_isStronglyPredictable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → Fin d → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    {b σ : (Fin d → ℝ) → Fin d → ℝ} {L M : ℝ} (hcoeff : IsLipschitzBoundSDECoeff L M b σ) :
    ∀ n i, IsStronglyPredictable ℱ (picardSeq hW X₀ b σ n i) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro n
  induction n with
  | zero =>
      intro i
      have hsa0 : StronglyAdapted ℱ (picardSeq hW X₀ b σ 0 i) :=
        fun t ↦ (hX₀_meas i).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))
      exact hsa0.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
  | succ n ih =>
      intro i
      have hb_bi := brownianIntegrable_comp_pi_of_bdd (P := P)
        (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.1 i) (fun x ↦ hcoeff.2.2.2.2.1 x i) ih
      have hσ_bi := brownianIntegrable_comp_pi_of_bdd (P := P)
        (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.2.1 i) (fun x ↦ hcoeff.2.2.2.2.2 x i) ih
      exact hW.isStronglyPredictable_itoProcess hc (hX₀_meas i) hb_bi.isStronglyPredictable hσ_bi

private def picardStepCoeff {d : ℕ} {Ω : Type*}
    (f : (Fin d → ℝ) → Fin d → ℝ) (Y : ℕ → Fin d → ℝ≥0 → Ω → ℝ)
    (n : ℕ) (i : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 => f (fun j ↦ Y k j t ω) i

private lemma picardSeq_isBrownianItoProcess {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → Fin d → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_L2 : ∀ i, MemLp (fun ω ↦ X₀ ω i) 2 P)
    {b σ : (Fin d → ℝ) → Fin d → ℝ} {L M : ℝ} (hcoeff : IsLipschitzBoundSDECoeff L M b σ) :
    ∀ n i, IsBrownianItoProcess hW (fun ω ↦ X₀ ω i)
      (picardStepCoeff b (picardSeq hW X₀ b σ) n i)
      (picardStepCoeff σ (picardSeq hW X₀ b σ) n i)
      (picardSeq hW X₀ b σ n i) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro n i
  cases n with
  | zero =>
      have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
        (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
      rw [isBrownianItoProcess_iff]
      refine ⟨hX₀_meas i, hX₀_L2 i, h0_bi, h0_bi,
        fun t ↦ (hX₀_meas i).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t)),
        .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
      filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω hI0
      have hI0' : hW.itoIntegral (fun _ _ ↦ 0) t ω = 0 := hI0
      have hb0 : picardStepCoeff b (picardSeq hW X₀ b σ) 0 i = fun _ _ ↦ 0 := rfl
      have hσ0 : picardStepCoeff σ (picardSeq hW X₀ b σ) 0 i = fun _ _ ↦ 0 := rfl
      dsimp only [picardSeq]
      rw [hb0, hσ0, hI0']
      simp
  | succ k =>
      have hpred := picardSeq_isStronglyPredictable hW hc hX₀_meas hcoeff k
      have hb_bi := brownianIntegrable_comp_pi_of_bdd (P := P)
        (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.1 i)
        (fun x ↦ hcoeff.2.2.2.2.1 x i) hpred
      have hσ_bi := brownianIntegrable_comp_pi_of_bdd (P := P)
        (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.2.1 i)
        (fun x ↦ hcoeff.2.2.2.2.2 x i) hpred
      exact hW.isBrownianItoProcess_itoProcess hc (hX₀_meas i) (hX₀_L2 i) hb_bi hσ_bi

/-- **Global strong existence for globally Lipschitz, uniformly bounded Brownian SDE systems**:
given a continuous filtered Brownian motion `W`, `ℱ 0`-measurable `L²(P)` initial data `X₀`, and
globally Lipschitz uniformly bounded coefficients `(b, σ)`, Picard iteration produces a strongly
`ℱ`-predictable strong `L²` solution `X` on `[0, ∞)`. -/
theorem exists_isBrownianSDESystemSolution_of_lipschitzBound
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → Fin d → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_L2 : ∀ i, MemLp (fun ω ↦ X₀ ω i) 2 P)
    {b σ : (Fin d → ℝ) → Fin d → ℝ} {L M : ℝ} (hcoeff : IsLipschitzBoundSDECoeff L M b σ) :
    ∃ X : Fin d → ℝ≥0 → Ω → ℝ,
      (∀ i, IsStronglyPredictable ℱ (X i)) ∧ IsBrownianSDESystemSolution hW X₀ b σ X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y := picardSeq hW X₀ b σ
  have hY_pred := picardSeq_isStronglyPredictable hW hc hX₀_meas hcoeff
  have hY_ito := picardSeq_isBrownianItoProcess hW hc hX₀_meas hX₀_L2 hcoeff
  have hdiff_ito (n : ℕ) (i : Fin d) :
      IsBrownianItoProcess hW (0 : Ω → ℝ)
        (picardStepCoeff b Y (n + 1) i - picardStepCoeff b Y n i)
        (picardStepCoeff σ Y (n + 1) i - picardStepCoeff σ Y n i)
        (Y (n + 1) i - Y n i) := by
    simpa only [sub_self] using (hY_ito (n + 1) i).sub hc (hY_ito n i)
  have hpicard_bound (T : ℕ) :
      ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
        ∀ n : ℕ, ∑ i : Fin d, ∫ ω, runningSup (Y (n + 1) i - Y n i) (T : ℝ≥0) ω ^ 2 ∂P ≤
          (C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B := by
    let C : ℝ := (3 * (T : ℝ) + 12) * (d : ℝ) ^ 2 * L ^ 2
    let B : ℝ := ∑ i : Fin d, ∫ ω, runningSup (Y 1 i - Y 0 i) (T : ℝ≥0) ω ^ 2 ∂P
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    refine ⟨C, B, hC, hB, fun n ↦ ?_⟩
    let Φ (k : ℕ) (s : ℝ) : ℝ :=
      ∑ i : Fin d, ∫ ω, runningSup (Y (k + 1) i - Y k i) s.toNNReal ω ^ 2 ∂P
    have hbound := iterated_integral_bound (f := Φ) (T := (T : ℝ)) hC
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun s hs ↦ Finset.sum_le_sum fun i _ ↦
        integral_mono_ae ((hdiff_ito 0 i).memLp_sSup_abs_Icc hc s.toNNReal).integrable_sq
          ((hdiff_ito 0 i).memLp_sSup_abs_Icc hc (T : ℝ≥0)).integrable_sq
          ((hdiff_ito 0 i).ae_continuous.mono fun _ hcZ ↦ by
            have hle : s.toNNReal ≤ (T : ℝ≥0) := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
            exact pow_le_pow_left₀ (runningSup_nonneg hcZ) (runningSup_mono hcZ hle) 2))
      (fun k s hs ↦ by
        have hsT : s.toNNReal ≤ (T : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
        have hstep := sum_integral_sq_runningSup_le_of_lip_dom hc
          (fun i ↦ hY_ito (k + 2) i) (fun i ↦ hY_ito (k + 1) i) (fun j ↦ hdiff_ito k j)
          (.of_forall fun ω r _ i ↦ ⟨hcoeff.2.2.1 _ _ i, hcoeff.2.2.2.1 _ _ i⟩) hsT
        simpa [Φ, C, Real.coe_toNNReal _ hs.1] using hstep)
      n (T : ℝ) ⟨Nat.cast_nonneg T, le_rfl⟩
    dsimp only [Φ] at hbound
    rw [Real.toNNReal_natCast] at hbound
    exact hbound
  have hbc (T : ℕ) (i : Fin d) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, runningSup (Y (n + 1) i - Y n i) (T : ℝ≥0) ω < (1 / 2 : ℝ) ^ n := by
    obtain ⟨C, B, hC, hB, hbound⟩ := hpicard_bound T
    let A (n : ℕ) : Set Ω :=
      {ω | (1 / 2 : ℝ) ^ n ≤ runningSup (Y (n + 1) i - Y n i) (T : ℝ≥0) ω}
    have hsum_ne : (∑' n, P (A n)) ≠ ∞ := by
      have hterm (n : ℕ) : P (A n) ≤
          ENNReal.ofReal ((4 * C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B) := by
        let A' : Set Ω := {ω | (1 / 2 : ℝ) ^ (2 * n) ≤
            runningSup (Y (n + 1) i - Y n i) (T : ℝ≥0) ω ^ 2}
        have hsub : A n ⊆ A' := by
          intro ω hω
          dsimp only [A, A', Set.mem_ofPred_eq] at hω ⊢
          calc (1 / 2 : ℝ) ^ (2 * n)
              = ((1 / 2 : ℝ) ^ n) ^ 2 := by rw [pow_mul']
            _ ≤ runningSup (Y (n + 1) i - Y n i) (T : ℝ≥0) ω ^ 2 :=
                pow_le_pow_left₀ (by positivity) hω 2
        have hmarkov : (1 / 2 : ℝ) ^ (2 * n) * P.real A' ≤
            ∫ ω, runningSup (Y (n + 1) i - Y n i) (T : ℝ≥0) ω ^ 2 ∂P :=
          mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            ((hdiff_ito n i).memLp_sSup_abs_Icc hc (T : ℝ≥0)).integrable_sq ((1 / 2 : ℝ) ^ (2 * n))
        have hsingle : ∫ ω, runningSup (Y (n + 1) i - Y n i) (T : ℝ≥0) ω ^ 2 ∂P ≤
            (C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B := by
          refine (Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (Finset.mem_univ i)).trans (hbound n)
        have hmono_real : P.real (A n) ≤ P.real A' :=
          ENNReal.toReal_mono (measure_ne_top P A') (measure_mono hsub)
        have hprod_le : (1 / 2 : ℝ) ^ (2 * n) * P.real (A n) ≤
            (C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B :=
          (mul_le_mul_of_nonneg_left hmono_real (by positivity)).trans (hmarkov.trans hsingle)
        have h4 : (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (2 * n) = 1 := by
          calc (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (2 * n)
              = (4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ 2) ^ n := by rw [pow_mul]
            _ = (4 * (1 / 2 : ℝ) ^ 2) ^ n := (mul_pow _ _ _).symm
            _ = 1 := by norm_num
        have hreal_le : P.real (A n) ≤ (4 * C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B := by
          calc P.real (A n)
              = (4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ (2 * n) * P.real (A n)) := by
                  rw [← mul_assoc, h4, one_mul]
            _ ≤ (4 : ℝ) ^ n * ((C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B) :=
                  mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = (4 * C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B := by rw [mul_pow]; ring
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n))]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hsumm : Summable (fun n ↦ (4 * C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B) :=
        (summable_pow_div_factorial_real (4 * C * (T : ℝ))).mul_right B
      exact ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
        exact ENNReal.ofReal_ne_top) (tsum_le_tsum hterm)
    exact (ae_eventually_notMem hsum_ne).mono fun ω hω ↦ hω.mono fun n hn ↦ lt_of_not_ge hn
  let X (i : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop (fun n ↦ Y n i t ω)
  have hX_pred (i : Fin d) : IsStronglyPredictable ℱ (X i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦ hY_pred n i
  have hX_unif : ∀ᵐ ω ∂P, ∀ (T : ℕ) (i : Fin d),
      TendstoUniformlyOn (fun n t ↦ Y n i t ω) (fun t ↦ X i t ω) atTop (Set.Iic (T : ℝ≥0)) := by
    filter_upwards [ae_all_iff.mpr fun T ↦ ae_all_iff.mpr fun i ↦ hbc T i,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ (hY_ito n i).ae_continuous]
      with ω hbcω hcYω T i
    have hev : ∀ᶠ n in atTop,
        ∀ t ∈ Set.Iic (T : ℝ≥0), ‖Y (n + 1) i t ω - Y n i t ω‖ ≤ (1 / 2 : ℝ) ^ n := by
      refine (hbcω T i).mono fun n hn t ht ↦ ?_
      rw [Real.norm_eq_abs]
      have hcont_sub : Continuous (fun u ↦ (Y (n + 1) i - Y n i) u ω) :=
        (hcYω (n + 1) i).sub (hcYω n i)
      exact (abs_le_runningSup hcont_sub ht).trans hn.le
    have hs := tendstoUniformlyOn_tsum_nat_eventually
      (f := fun n t ↦ Y (n + 1) i t ω - Y n i t ω) (s := Set.Iic (T : ℝ≥0))
      (summable_geometric_of_lt_one (by positivity) (by norm_num)) hev
    have hconst : TendstoUniformlyOn (fun (_ : ℕ) t ↦ Y 0 i t ω)
        (fun t ↦ Y 0 i t ω) atTop (Set.Iic (T : ℝ≥0)) :=
      fun _ hV ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hV
    have ht : TendstoUniformlyOn (fun n t ↦ Y n i t ω)
        (fun t ↦ (∑' n, (Y (n + 1) i t ω - Y n i t ω)) + Y 0 i t ω)
        atTop (Set.Iic (T : ℝ≥0)) := by
      have htel (n : ℕ) (t : ℝ≥0) :
          ∑ k ∈ Finset.range n, (Y (k + 1) i t ω - Y k i t ω) = Y n i t ω - Y 0 i t ω :=
        Finset.sum_range_sub (fun k ↦ Y k i t ω) n
      simpa only [Pi.add_def, htel, sub_add_cancel] using hs.add hconst
    exact ht.congr_right fun t ht' ↦ (ht.tendsto_at ht').limUnder_eq.symm
  have hX_cont (i : Fin d) : ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω) := by
    filter_upwards [hX_unif, ae_all_iff.mpr fun n ↦ (hY_ito n i).ae_continuous] with ω hunif hcYω
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨T, hT⟩ := exists_nat_gt t
    exact ((hunif T i).continuousOn (Frequently.of_forall fun n ↦ (hcYω n).continuousOn) t
      hT.le).continuousAt (Iic_mem_nhds hT)
  refine ⟨X, hX_pred, fun i ↦ ?_⟩
  have hb_bi := brownianIntegrable_comp_pi_of_bdd (P := P)
    (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.1 i) (fun x ↦ hcoeff.2.2.2.2.1 x i) hX_pred
  have hσ_bi := brownianIntegrable_comp_pi_of_bdd (P := P)
    (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.2.1 i) (fun x ↦ hcoeff.2.2.2.2.2 x i) hX_pred
  rw [isBrownianItoProcess_iff]
  refine ⟨hX₀_meas i, hX₀_L2 i, hb_bi, hσ_bi,
    fun t ↦ (hX_pred i).stronglyAdapted t, hX_cont i, fun t ↦ ?_⟩
  let σn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := σ (fun j ↦ Y n j s ω) i
  let σlim (s : ℝ≥0) (ω : Ω) : ℝ := σ (fun j ↦ X j s ω) i
  have hσn_bi (n : ℕ) : BrownianIntegrable ℱ P (σn n) :=
    brownianIntegrable_comp_pi_of_bdd (P := P)
      (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.2.1 i)
      (fun x ↦ hcoeff.2.2.2.2.2 x i) (hY_pred n)
  have hL2_lim : Tendsto (fun n ↦ eLpNorm (hW.itoIntegral (σn n) t - hW.itoIntegral σlim t) 2 P)
      atTop (𝓝 0) := by
    have heq_norm (n : ℕ) :
        eLpNorm (hW.itoIntegral (σn n) t - hW.itoIntegral σlim t) 2 P =
          eLpNorm (hW.itoIntegral (σn n - σlim) t) 2 P :=
      eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hσn_bi n) hσ_bi).ae_eq_eval t).symm
    simp_rw [heq_norm]
    refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun n ↦ hW.memLp_itoIntegral hc ((hσn_bi n).sub hσ_bi) t) ?_
    have hsq_eq (n : ℕ) : ∫ ω, (hW.itoIntegral (σn n - σlim) t ω) ^ 2 ∂P =
        ∫ p, ((σn n - σlim) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) :=
      hW.integral_sq_itoIntegral hc ((hσn_bi n).sub hσ_bi) t
    simp_rw [hsq_eq]
    rw [show (0 : ℝ) = ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure t).prod P) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ 2)
      (fun n ↦ (((hσn_bi n).sub hσ_bi).memLp_timeMeasure t).integrable_sq.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun p ↦ ?_) ?_
    · dsimp only [Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hdiff_bdd : |σn n p.1 p.2 - σlim p.1 p.2| ≤ 2 * M := by
        calc |σn n p.1 p.2 - σlim p.1 p.2|
            ≤ |σn n p.1 p.2| + |σlim p.1 p.2| := abs_sub _ _
          _ ≤ M + M := add_le_add (hcoeff.2.2.2.2.2 _ i) (hcoeff.2.2.2.2.2 _ i)
          _ = 2 * M := by ring
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bdd 2
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hX_unif] with ⟨s, ω⟩ hunif
      obtain ⟨T, hT⟩ := exists_nat_ge s
      have hlim_j (j : Fin d) : Tendsto (fun n ↦ Y n j s ω) atTop (𝓝 (X j s ω)) :=
        (hunif T j).tendsto_at hT
      have hσ_tendsto : Tendsto (fun n ↦ σn n s ω) atTop (𝓝 (σlim s ω)) :=
        (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.2.1 i).continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr hlim_j)
      have hsq_tendsto : Tendsto (fun n ↦ (σn n s ω - σlim s ω) ^ 2) atTop
          (𝓝 ((σlim s ω - σlim s ω) ^ 2)) :=
        (hσ_tendsto.sub tendsto_const_nhds).pow 2
      simpa using hsq_tendsto
  obtain ⟨φ, hφ, hae_ito⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      hL2_lim).exists_seq_tendsto_ae
  filter_upwards [hX_unif, hae_ito,
    ae_all_iff.mpr fun k ↦ (hY_ito (φ k + 1) i).ae_eq_decomp t] with ω hunif hito_ω hdecomp_ω
  obtain ⟨T, hT⟩ := exists_nat_ge t
  have hX_lhs : Tendsto (fun k ↦ Y (φ k + 1) i t ω) atTop (𝓝 (X i t ω)) :=
    ((hunif T i).tendsto_at hT).comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hb_int : Tendsto (fun k ↦ ∫ s, b (fun j ↦ Y (φ k) j s ω) i ∂(timeMeasure t))
      atTop (𝓝 (∫ s, b (fun j ↦ X j s ω) i ∂(timeMeasure t))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ ((isStronglyPredictable_comp_pi
        (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.1 i) (hY_pred (φ k))).mono
        ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
        |>.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ .of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hcoeff.2.2.2.2.1 _ i) (.of_forall fun s ↦ ?_)
    obtain ⟨Ts, hTs⟩ := exists_nat_ge s
    have hlim_j (j : Fin d) : Tendsto (fun k ↦ Y (φ k) j s ω) atTop (𝓝 (X j s ω)) :=
      ((hunif Ts j).tendsto_at hTs).comp hφ.tendsto_atTop
    exact (continuous_coord_of_lipschitz hcoeff.1 hcoeff.2.2.1 i).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hlim_j)
  have h_rhs : Tendsto (fun k ↦ X₀ ω i +
      (∫ s, b (fun j ↦ Y (φ k) j s ω) i ∂(timeMeasure t)) + hW.itoIntegral (σn (φ k)) t ω)
      atTop (𝓝 (X₀ ω i + (∫ s, b (fun j ↦ X j s ω) i ∂(timeMeasure t)) +
        hW.itoIntegral σlim t ω)) :=
    (tendsto_const_nhds.add hb_int).add hito_ω
  have heq_seq (k : ℕ) : Y (φ k + 1) i t ω = X₀ ω i +
      (∫ s, b (fun j ↦ Y (φ k) j s ω) i ∂(timeMeasure t)) + hW.itoIntegral (σn (φ k)) t ω :=
    hdecomp_ω k
  exact tendsto_nhds_unique hX_lhs (h_rhs.congr fun k ↦ (heq_seq k).symm)

/-! ### 5. Global Pathwise Uniqueness and Stopped Local Uniqueness -/

/-- **Global pathwise uniqueness for globally Lipschitz Brownian SDE systems**: any two strong `L²`
solutions `X` and `Y` sharing the same initial condition `X₀` and globally Lipschitz coefficients
`(b, σ)` are `P`-indistinguishable in every coordinate. -/
theorem isBrownianSDESystemSolution_indist_of_lipschitz
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → Fin d → ℝ} {b σ : (Fin d → ℝ) → Fin d → ℝ}
    {L : ℝ} (hlip : IsLipschitzSDECoeff L b σ)
    {X Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianSDESystemSolution hW X₀ b σ X)
    (hY : IsBrownianSDESystemSolution hW X₀ b σ Y) :
    ∀ i : Fin d, X i ≡ᵐ[P] Y i := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdiff_ito (i : Fin d) : IsBrownianItoProcess hW (0 : Ω → ℝ)
      ((fun t ω ↦ b (fun j ↦ X j t ω) i) - (fun t ω ↦ b (fun j ↦ Y j t ω) i))
      ((fun t ω ↦ σ (fun j ↦ X j t ω) i) - (fun t ω ↦ σ (fun j ↦ Y j t ω) i))
      (X i - Y i) := by
    simpa only [sub_self] using (hX i).sub hc (hY i)
  have hzero_on (T : ℝ≥0) (i : Fin d) :
      ∫ ω, runningSup (X i - Y i) T ω ^ 2 ∂P = 0 := by
    let C : ℝ := (3 * (T : ℝ) + 12) * (d : ℝ) ^ 2 * L ^ 2
    let B : ℝ := ∑ j : Fin d, ∫ ω, runningSup (X j - Y j) T ω ^ 2 ∂P
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    let Φ (_ : ℕ) (s : ℝ) : ℝ := ∑ j : Fin d, ∫ ω, runningSup (X j - Y j) s.toNNReal ω ^ 2 ∂P
    have hiter := iterated_integral_bound (f := Φ) (T := (T : ℝ)) hC
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun s hs ↦ Finset.sum_le_sum fun j _ ↦
        integral_mono_ae ((hdiff_ito j).memLp_sSup_abs_Icc hc s.toNNReal).integrable_sq
          ((hdiff_ito j).memLp_sSup_abs_Icc hc T).integrable_sq
          ((hdiff_ito j).ae_continuous.mono fun _ hcZ ↦ by
            have hle : s.toNNReal ≤ T := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
            exact pow_le_pow_left₀ (runningSup_nonneg hcZ) (runningSup_mono hcZ hle) 2))
      (fun _ s hs ↦ by
        have hsT : s.toNNReal ≤ T := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
        have hstep := sum_integral_sq_runningSup_le_of_lip_dom hc hX hY hdiff_ito
          (.of_forall fun ω r _ j ↦ ⟨hlip.2.1 _ _ j, hlip.2.2 _ _ j⟩) hsT
        simpa [Φ, C, Real.coe_toNNReal _ hs.1] using hstep)
    have hB_le : B ≤ 0 := by
      have ht0 : Tendsto (fun n ↦ (C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B) atTop (𝓝 0) := by
        simpa using (summable_pow_div_factorial_real (C * (T : ℝ))).tendsto_atTop_zero.mul_const B
      refine ge_of_tendsto' ht0 fun n ↦ ?_
      have h := hiter n (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
      dsimp only [Φ] at h
      rw [Real.toNNReal_coe] at h
      exact h
    have hB_eq : B = 0 := le_antisymm hB_le hB
    exact le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans_eq hB_eq)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  intro i
  rw [indist_iff_forall_ae_eq (hX i).ae_continuous (hY i).ae_continuous]
  intro T
  have hint_eq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((hdiff_ito i).memLp_sSup_abs_Icc hc T).integrable_sq).mp (hzero_on T i)
  filter_upwards [hint_eq, (hdiff_ito i).ae_continuous] with ω hω hcZ
  have hsq0 : runningSup (X i - Y i) T ω = 0 := sq_eq_zero_iff.mp hω
  have habs0 : |X i T ω - Y i T ω| ≤ 0 :=
    (abs_le_runningSup hcZ le_rfl).trans_eq hsq0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

private lemma isBrownianItoProcess_stoppedProcess_canonical {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ b σ X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsBrownianItoProcess hW X₀
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b t ω else 0)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then σ t ω else 0)
      (MeasureTheory.stoppedProcess (hW.itoProcess X₀ b σ) τ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Xcan := hW.itoProcess X₀ b σ
  have hXcan_ito : IsItoProcess ℱ W P Xcan b σ :=
    hW.isItoProcess_itoProcess hc hX.stronglyMeasurable_init hX.memLp_init
      hX.brownianIntegrable_drift hX.brownianIntegrable_diffusion
  have hstop_ito := hXcan_ito.stoppedProcess hτ
  rw [isBrownianItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init, hX.memLp_init,
    hX.brownianIntegrable_drift.ite_le hτ, hX.brownianIntegrable_diffusion.ite_le hτ,
    hstop_ito.stronglyAdapted_X, hstop_ito.ae_continuous_X, fun t ↦ ?_⟩
  filter_upwards [hstop_ito.eq_indist, hW.itoIntegral_zero_ae_eq hc hX.brownianIntegrable_diffusion,
    (hW.localItoIntegral_eq_itoIntegral_indist hc
      (hX.brownianIntegrable_diffusion.ite_le hτ)).ae_eq_eval t] with ω heq hI0 hloc
  have hI0' : hW.itoIntegral σ 0 ω = 0 := hI0
  have h0 : MeasureTheory.stoppedProcess Xcan τ 0 ω = X₀ ω := by
    rw [stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
    simp [Xcan, hI0']
  have heqt := heq t
  have hloc' :
      hW.localItoIntegral (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then σ s ω' else 0) t ω =
        hW.itoIntegral (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then σ s ω' else 0) t ω := hloc
  rw [h0, hloc'] at heqt
  dsimp only [Xcan] at heqt
  have htm : timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
    rw [timeMeasure_def, nnvolume_def]
  rw [htm]
  exact heqt

/-- **Stopped local pathwise uniqueness for Brownian SDE systems**: if `X` solves `(b₁, σ₁)` and
`Y` solves `(b₂, σ₂)` with the same initial data `X₀`, `(b₂, σ₂)` are globally Lipschitz, `τ` is
an `ℱ`-stopping time, and `b₁ = b₂`, `σ₁ = σ₂` on a set `U` containing `X_t` up to time `τ`
almost surely, then `stoppedProcess (X i) τ ≡ᵐ[P] stoppedProcess (Y i) τ` for every coordinate `i`.
-/
theorem isBrownianSDESystemSolution_stopped_indist_of_eqOn
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → Fin d → ℝ} {b₁ σ₁ b₂ σ₂ : (Fin d → ℝ) → Fin d → ℝ}
    {L : ℝ} (hlip : IsLipschitzSDECoeff L b₂ σ₂)
    {X Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianSDESystemSolution hW X₀ b₁ σ₁ X)
    (hY : IsBrownianSDESystemSolution hW X₀ b₂ σ₂ Y)
    {U : Set (Fin d → ℝ)} (heq_b : Set.EqOn b₁ b₂ U) (heq_σ : Set.EqOn σ₁ σ₂ U)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hX_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → (fun j ↦ X j t ω) ∈ U) :
    ∀ i : Fin d,
      MeasureTheory.stoppedProcess (X i) τ ≡ᵐ[P] MeasureTheory.stoppedProcess (Y i) τ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Xcan (i : Fin d) : ℝ≥0 → Ω → ℝ := hW.itoProcess (fun ω ↦ X₀ ω i)
    (fun t ω ↦ b₁ (fun j ↦ X j t ω) i) (fun t ω ↦ σ₁ (fun j ↦ X j t ω) i)
  let Ycan (i : Fin d) : ℝ≥0 → Ω → ℝ := hW.itoProcess (fun ω ↦ X₀ ω i)
    (fun t ω ↦ b₂ (fun j ↦ Y j t ω) i) (fun t ω ↦ σ₂ (fun j ↦ Y j t ω) i)
  let Xst (i : Fin d) : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess (Xcan i) τ
  let Yst (i : Fin d) : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess (Ycan i) τ
  have hXst_ito (i : Fin d) := isBrownianItoProcess_stoppedProcess_canonical hc (hX i) hτ
  have hYst_ito (i : Fin d) := isBrownianItoProcess_stoppedProcess_canonical hc (hY i) hτ
  have hdiff_ito (i : Fin d) : IsBrownianItoProcess hW (0 : Ω → ℝ)
      ((fun (t : ℝ≥0) (ω : Ω) ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b₁ (fun j ↦ X j t ω) i else 0) -
        (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b₂ (fun j ↦ Y j t ω) i else 0))
      ((fun (t : ℝ≥0) (ω : Ω) ↦ if (t : WithTop ℝ≥0) ≤ τ ω then σ₁ (fun j ↦ X j t ω) i else 0) -
        (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : WithTop ℝ≥0) ≤ τ ω then σ₂ (fun j ↦ Y j t ω) i else 0))
      (Xst i - Yst i) := by
    simpa only [sub_self] using (hXst_ito i).sub hc (hYst_ito i)
  have hdom_T (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i : Fin d,
      |(if (s : WithTop ℝ≥0) ≤ τ ω then b₁ (fun j ↦ X j s ω) i else 0) -
        (if (s : WithTop ℝ≥0) ≤ τ ω then b₂ (fun j ↦ Y j s ω) i else 0)| ≤
          L * ∑ j, |(Xst j - Yst j) s ω| ∧
      |(if (s : WithTop ℝ≥0) ≤ τ ω then σ₁ (fun j ↦ X j s ω) i else 0) -
        (if (s : WithTop ℝ≥0) ≤ τ ω then σ₂ (fun j ↦ Y j s ω) i else 0)| ≤
          L * ∑ j, |(Xst j - Yst j) s ω| := by
    filter_upwards [hX_in, ae_all_iff.mpr fun j ↦ (hX j).indist_itoProcess hc,
      ae_all_iff.mpr fun j ↦ (hY j).indist_itoProcess hc] with ω hUω hXeq hYeq s _ i
    by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [ite_eq_left hsτ, ite_eq_left hsτ, ite_eq_left hsτ, ite_eq_left hsτ]
      have hb12 : b₁ (fun j ↦ X j s ω) i = b₂ (fun j ↦ X j s ω) i :=
        congrFun (heq_b (hUω s hsτ)) i
      have hσ12 : σ₁ (fun j ↦ X j s ω) i = σ₂ (fun j ↦ X j s ω) i :=
        congrFun (heq_σ (hUω s hsτ)) i
      have hsum_eq : ∑ j : Fin d, |X j s ω - Y j s ω| = ∑ j : Fin d, |(Xst j - Yst j) s ω| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hXs : X j s ω = Xcan j s ω := hXeq j s
        have hYs : Y j s ω = Ycan j s ω := hYeq j s
        dsimp only [Pi.sub_apply, Xst, Yst]
        rw [stoppedProcess_eq_of_le hsτ, stoppedProcess_eq_of_le hsτ, ← hXs, ← hYs]
      rw [hb12, hσ12, ← hsum_eq]
      exact ⟨hlip.2.1 _ _ i, hlip.2.2 _ _ i⟩
    · rw [ite_eq_right hsτ, ite_eq_right hsτ, ite_eq_right hsτ, ite_eq_right hsτ,
        sub_self, abs_zero]
      exact ⟨mul_nonneg hlip.1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        mul_nonneg hlip.1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩
  have hst_ind (i : Fin d) : Xst i ≡ᵐ[P] Yst i := by
    rw [indist_iff_forall_ae_eq (hXst_ito i).ae_continuous (hYst_ito i).ae_continuous]
    intro T
    let C : ℝ := (3 * (T : ℝ) + 12) * (d : ℝ) ^ 2 * L ^ 2
    let B : ℝ := ∑ j : Fin d, ∫ ω, runningSup (Xst j - Yst j) T ω ^ 2 ∂P
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    let Φ (_ : ℕ) (s : ℝ) : ℝ := ∑ j : Fin d, ∫ ω, runningSup (Xst j - Yst j) s.toNNReal ω ^ 2 ∂P
    have hiter := iterated_integral_bound (f := Φ) (T := (T : ℝ)) hC
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun s hs ↦ Finset.sum_le_sum fun j _ ↦
        integral_mono_ae ((hdiff_ito j).memLp_sSup_abs_Icc hc s.toNNReal).integrable_sq
          ((hdiff_ito j).memLp_sSup_abs_Icc hc T).integrable_sq
          ((hdiff_ito j).ae_continuous.mono fun _ hcZ ↦ by
            have hle : s.toNNReal ≤ T := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
            exact pow_le_pow_left₀ (runningSup_nonneg hcZ) (runningSup_mono hcZ hle) 2))
      (fun _ s hs ↦ by
        have hsT : s.toNNReal ≤ T := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
        have hstep := sum_integral_sq_runningSup_le_of_lip_dom hc hXst_ito hYst_ito hdiff_ito
          (hdom_T T) hsT
        simpa [Φ, C, Real.coe_toNNReal _ hs.1] using hstep)
    have hB_le : B ≤ 0 := by
      have ht0 : Tendsto (fun n ↦ (C * (T : ℝ)) ^ n / (n.factorial : ℝ) * B) atTop (𝓝 0) := by
        simpa using (summable_pow_div_factorial_real (C * (T : ℝ))).tendsto_atTop_zero.mul_const B
      refine ge_of_tendsto' ht0 fun n ↦ ?_
      have h := hiter n (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
      dsimp only [Φ] at h
      rw [Real.toNNReal_coe] at h
      exact h
    have hB_eq : B = 0 := le_antisymm hB_le hB
    have h0_int : ∫ ω, runningSup (Xst i - Yst i) T ω ^ 2 ∂P = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (Finset.mem_univ i)).trans_eq hB_eq)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hint_eq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((hdiff_ito i).memLp_sSup_abs_Icc hc T).integrable_sq).mp h0_int
    filter_upwards [hint_eq, (hdiff_ito i).ae_continuous] with ω hω hcZ
    have hsq0 : runningSup (Xst i - Yst i) T ω = 0 := sq_eq_zero_iff.mp hω
    have habs0 : |Xst i T ω - Yst i T ω| ≤ 0 :=
      (abs_le_runningSup hcZ le_rfl).trans_eq hsq0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)
  intro i
  have hX_stop : MeasureTheory.stoppedProcess (X i) τ ≡ᵐ[P] Xst i :=
    ((hX i).indist_itoProcess hc).mono fun ω hω t ↦ by
      by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
      · dsimp only [Xst, Xcan]
        rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle]; exact hω t
      · dsimp only [Xst, Xcan]
        rw [stoppedProcess_eq_of_ge (not_le.mp hle).le,
          stoppedProcess_eq_of_ge (not_le.mp hle).le]; exact hω _
  have hY_stop : MeasureTheory.stoppedProcess (Y i) τ ≡ᵐ[P] Yst i :=
    ((hY i).indist_itoProcess hc).mono fun ω hω t ↦ by
      by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
      · dsimp only [Yst, Ycan]
        rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle]; exact hω t
      · dsimp only [Yst, Ycan]
        rw [stoppedProcess_eq_of_ge (not_le.mp hle).le,
          stoppedProcess_eq_of_ge (not_le.mp hle).le]; exact hω _
  exact hX_stop.trans ((hst_ind i).trans hY_stop.symm)

end ProbabilityTheory

end
end
