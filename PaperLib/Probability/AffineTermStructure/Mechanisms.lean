module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.LevyProcess.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Conservative CBI Generators, Characteristic Mechanisms, and Parameter Identifiability

This module formalizes the analytical generator and characteristic-mechanism theory of
conservative continuous-state branching processes with immigration (CBI processes) on $[0, \infty)$:

1. **Spectrally positive and subordinator Lévy-measure bridges**: exact equivalences identifying
   `IsSpectrallyPositiveLevyMeasure` and `IsSubordinatorLevyMeasure` with concentration on
   $(0, \infty)$ and integrability of $y \mapsto \min(1, y^2)$ and $y \mapsto \min(1, y)$.
2. **Admissible CBI parameters, Filipović core, generator, and mechanisms**: `CBIParams`,
   special cases `CBIParams.zero`, `CBIParams.deterministic`, and `CBIParams.cir`, exponential test
   functions `expNegTest`, the core `atsTestDomain`, the conservative CBI generator `cbiGenerator`,
   and the characteristic mechanisms `CBIParams.branchingMechanism` and
   `CBIParams.immigrationMechanism`.
3. **Integrability, eigenstructure, continuity, and linear compensation**: kernel bounds and
   Bochner integrability, exact action on exponential test functions (`cbiGenerator_expNegTest`),
   continuity and monotonicity on $[0, \infty)$, linear upper bound on the branching mechanism, and
   linear-compensation reparametrizations under finite large-jump first moments
   (`CBIParams.branchingMechanism_eq_linearComp`, `cbiGenerator_eq_linearComp`).
4. **Uniqueness of admissible CBI parameters**: weighted Laplace determinacy on $(0, \infty)$
   (`measure_eq_of_Iic_zero_of_weighted_laplace_eq`) and full identifiability of $(c, \beta,
   \tilde{b}, m, \mu)$ from the mechanisms (`CBIParams.ext_of_mechanisms_eq`) and from
   `cbiGenerator` on `atsTestDomain` (`CBIParams.ext_of_cbiGenerator_eq`) via forward differences.

## Main declarations

* `ProbabilityTheory.isSpectrallyPositiveLevyMeasure_iff_Ioi`,
  `ProbabilityTheory.isSubordinatorLevyMeasure_iff_Ioi`.
* `ProbabilityTheory.CBIParams`, `ProbabilityTheory.CBIParams.zero`,
  `ProbabilityTheory.CBIParams.deterministic`, `ProbabilityTheory.CBIParams.cir`.
* `ProbabilityTheory.expNegTest`, `ProbabilityTheory.atsExpHull`,
  `ProbabilityTheory.atsCompactC2`, `ProbabilityTheory.atsTestDomain`,
  `ProbabilityTheory.cbiGenerator`, `ProbabilityTheory.CBIParams.branchingMechanism`,
  `ProbabilityTheory.CBIParams.immigrationMechanism`.
* `ProbabilityTheory.cbiGenerator_expNegTest`,
  `ProbabilityTheory.CBIParams.continuousOn_immigrationMechanism`,
  `ProbabilityTheory.CBIParams.continuousOn_branchingMechanism`,
  `ProbabilityTheory.CBIParams.concaveOn_immigrationMechanism`,
  `ProbabilityTheory.CBIParams.concaveOn_branchingMechanism`,
  `ProbabilityTheory.CBIParams.immigrationMechanism_pos_of_exists_pos`,
  `ProbabilityTheory.CBIParams.lipschitzOn_branchingMechanism_Icc`,
  `ProbabilityTheory.CBIParams.branchingMechanism_ge_neg_linear_on_Icc`,
  `ProbabilityTheory.CBIParams.branchingMechanism_le_linear`,
  `ProbabilityTheory.CBIParams.branchingMechanism_eq_linearComp`,
  `ProbabilityTheory.cbiGenerator_eq_linearComp`.
* `ProbabilityTheory.measure_eq_of_Iic_zero_of_weighted_laplace_eq`,
  `ProbabilityTheory.CBIParams.ext_of_mechanisms_eq`,
  `ProbabilityTheory.CBIParams.ext_of_cbiGenerator_eq`.

## References

* Michał Barski, Rafał Łochowski, *Affine term structure models driven by independent Lévy
  processes*, arXiv:2402.07503 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Spectrally positive and subordinator Lévy-measure characterizations on $(0, \infty)$ -/

section LevyMeasureBridges

private lemma lintegral_eq_setLIntegral_Ioi_of_Iic_zero {μ : Measure ℝ} (h0 : μ (Iic 0) = 0)
    (f : ℝ → ℝ≥0∞) : ∫⁻ y, f y ∂μ = ∫⁻ y in Ioi 0, f y ∂μ := by
  have hd : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2
  calc
    ∫⁻ y, f y ∂μ = ∫⁻ y in univ, f y ∂μ := by rw [Measure.restrict_univ]
    _ = ∫⁻ y in Iic (0 : ℝ) ∪ Ioi 0, f y ∂μ := by rw [Iic_union_Ioi]
    _ = (∫⁻ y in Iic (0 : ℝ), f y ∂μ) + ∫⁻ y in Ioi 0, f y ∂μ :=
      lintegral_union measurableSet_Ioi hd
    _ = ∫⁻ y in Ioi 0, f y ∂μ := by
      rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure, zero_add]

/-- A Borel measure $\mu$ on $\mathbb{R}$ is a spectrally positive Lévy measure if and only if
$\mu((-\infty, 0]) = 0$ and $\int_{(0, \infty)} \min(1, y^2)\,\mu(\mathrm{d}y) < \infty$. -/
theorem isSpectrallyPositiveLevyMeasure_iff_Ioi {μ : Measure ℝ} :
    IsSpectrallyPositiveLevyMeasure μ ↔
      μ (Iic 0) = 0 ∧ ∫⁻ y in Ioi 0, ENNReal.ofReal (min 1 (y ^ 2)) ∂μ < ∞ := by
  refine ⟨fun ⟨⟨_, hfin⟩, h0⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hfin⟩ ↦ ⟨⟨?_, ?_⟩, h0⟩⟩
  · rw [lintegral_eq_setLIntegral_Ioi_of_Iic_zero h0] at hfin
    refine (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_).trans_lt hfin
    rw [Real.norm_eq_abs, sq_abs, min_comm]
  · exact measure_mono_null (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) h0
  · rw [lintegral_eq_setLIntegral_Ioi_of_Iic_zero h0]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_).trans_lt hfin
    rw [Real.norm_eq_abs, sq_abs, min_comm]

/-- A Borel measure $m$ on $\mathbb{R}$ is a subordinator Lévy measure if and only if
$m((-\infty, 0]) = 0$ and $\int_{(0, \infty)} \min(1, y)\,m(\mathrm{d}y) < \infty$. -/
theorem isSubordinatorLevyMeasure_iff_Ioi {m : Measure ℝ} :
    IsSubordinatorLevyMeasure m ↔
      m (Iic 0) = 0 ∧ ∫⁻ y in Ioi 0, ENNReal.ofReal (min 1 y) ∂m < ∞ := by
  rw [isSubordinatorLevyMeasure_iff_finiteVariation]
  refine ⟨fun ⟨hsp, _, hfv⟩ ↦ ⟨hsp.2, ?_⟩, fun ⟨h0, hfin⟩ ↦ ?_⟩
  · rw [lintegral_eq_setLIntegral_Ioi_of_Iic_zero hsp.2] at hfv
    refine (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_).trans_lt hfv
    rw [Real.norm_eq_abs, abs_of_pos hy, min_comm]
  · have hsp : IsSpectrallyPositiveLevyMeasure m := by
      refine isSpectrallyPositiveLevyMeasure_iff_Ioi.mpr ⟨h0, ?_⟩
      refine (lintegral_mono_ae ?_).trans_lt hfin
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_right (by nlinarith), min_eq_right hy1]; nlinarith
      · rw [min_eq_left (by nlinarith), min_eq_left hy1]
    refine ⟨hsp, hsp.1, ?_⟩
    rw [lintegral_eq_setLIntegral_Ioi_of_Iic_zero h0]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_).trans_lt hfin
    rw [Real.norm_eq_abs, abs_of_pos hy, min_comm]

/-- The zero measure is a spectrally positive Lévy measure. -/
theorem isSpectrallyPositiveLevyMeasure_zero :
    IsSpectrallyPositiveLevyMeasure (0 : Measure ℝ) :=
  ⟨⟨by simp, by simp⟩, by simp⟩

end LevyMeasureBridges

/-! ### Admissible CBI parameters, test domain, generator, and characteristic mechanisms -/

/-- Admissible parameter quintuple $(c, \beta, \tilde{b}, m, \mu)$ for a conservative
continuous-state branching process with immigration (CBI process) in Filipović's canonical form. -/
@[ext]
structure CBIParams where
  /-- State-linear Feller diffusion coefficient $c \ge 0$. -/
  diffCoeff : ℝ
  /-- Nonnegativity of the diffusion coefficient. -/
  diffCoeff_nonneg : 0 ≤ diffCoeff := by positivity
  /-- Linear drift coefficient $\beta \in \mathbb{R}$ relative to $(1 \wedge y)$-compensated
  branching jumps. -/
  linDrift : ℝ
  /-- Uncompensated state-independent immigration drift $\tilde{b} \ge 0$. -/
  immDrift : ℝ
  /-- Nonnegativity of the immigration drift. -/
  immDrift_nonneg : 0 ≤ immDrift := by positivity
  /-- State-independent immigration jump measure $m$ concentrated on $(0, \infty)$ with
  $\int_{(0, \infty)} (1 \wedge y)\,m(\mathrm{d}y) < \infty$. -/
  immMeasure : Measure ℝ
  /-- State-linear branching jump measure $\mu$ concentrated on $(0, \infty)$ with
  $\int_{(0, \infty)} (1 \wedge y^2)\,\mu(\mathrm{d}y) < \infty$. -/
  branchMeasure : Measure ℝ
  /-- Subordinator Lévy-measure admissibility of `immMeasure`. -/
  isSubordinator_imm : IsSubordinatorLevyMeasure immMeasure
  /-- Spectrally positive Lévy-measure admissibility of `branchMeasure`. -/
  isSpectrallyPositive_branch : IsSpectrallyPositiveLevyMeasure branchMeasure

namespace CBIParams

/-- Trivial zero CBI parameter tuple $(0, 0, 0, 0, 0)$. -/
def zero : CBIParams where
  diffCoeff := 0
  diffCoeff_nonneg := le_rfl
  linDrift := 0
  immDrift := 0
  immDrift_nonneg := le_rfl
  immMeasure := 0
  branchMeasure := 0
  isSubordinator_imm := ⟨isSpectrallyPositiveLevyMeasure_zero, by simp⟩
  isSpectrallyPositive_branch := isSpectrallyPositiveLevyMeasure_zero

instance : Inhabited CBIParams := ⟨zero⟩

@[simp, grind =] lemma zero_diffCoeff : zero.diffCoeff = 0 := rfl

@[simp, grind =] lemma zero_linDrift : zero.linDrift = 0 := rfl

@[simp, grind =] lemma zero_immDrift : zero.immDrift = 0 := rfl

@[simp, grind =] lemma zero_immMeasure : zero.immMeasure = 0 := rfl

@[simp, grind =] lemma zero_branchMeasure : zero.branchMeasure = 0 := rfl

/-- Deterministic affine CBI parameter tuple $(0, a, b, 0, 0)$ for $a \in \mathbb{R}$ and
$b \ge 0$. -/
def deterministic (a b : ℝ) (hb : 0 ≤ b) : CBIParams where
  diffCoeff := 0
  diffCoeff_nonneg := le_rfl
  linDrift := a
  immDrift := b
  immDrift_nonneg := hb
  immMeasure := 0
  branchMeasure := 0
  isSubordinator_imm := ⟨isSpectrallyPositiveLevyMeasure_zero, by simp⟩
  isSpectrallyPositive_branch := isSpectrallyPositiveLevyMeasure_zero

@[simp, grind =] lemma deterministic_diffCoeff (a b : ℝ) (hb : 0 ≤ b) :
    (deterministic a b hb).diffCoeff = 0 := rfl

@[simp, grind =] lemma deterministic_linDrift (a b : ℝ) (hb : 0 ≤ b) :
    (deterministic a b hb).linDrift = a := rfl

@[simp, grind =] lemma deterministic_immDrift (a b : ℝ) (hb : 0 ≤ b) :
    (deterministic a b hb).immDrift = b := rfl

@[simp, grind =] lemma deterministic_immMeasure (a b : ℝ) (hb : 0 ≤ b) :
    (deterministic a b hb).immMeasure = 0 := rfl

@[simp, grind =] lemma deterministic_branchMeasure (a b : ℝ) (hb : 0 ≤ b) :
    (deterministic a b hb).branchMeasure = 0 := rfl

/-- Cox–Ingersoll–Ross (CIR) diffusion parameter tuple $(c, a, b, 0, 0)$ for $c \ge 0$,
$a \in \mathbb{R}$, and $b \ge 0$. -/
def cir (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) : CBIParams where
  diffCoeff := c
  diffCoeff_nonneg := hc
  linDrift := a
  immDrift := b
  immDrift_nonneg := hb
  immMeasure := 0
  branchMeasure := 0
  isSubordinator_imm := ⟨isSpectrallyPositiveLevyMeasure_zero, by simp⟩
  isSpectrallyPositive_branch := isSpectrallyPositiveLevyMeasure_zero

@[simp, grind =] lemma cir_diffCoeff (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (cir c a b hc hb).diffCoeff = c := rfl

@[simp, grind =] lemma cir_linDrift (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (cir c a b hc hb).linDrift = a := rfl

@[simp, grind =] lemma cir_immDrift (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (cir c a b hc hb).immDrift = b := rfl

@[simp, grind =] lemma cir_immMeasure (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (cir c a b hc hb).immMeasure = 0 := rfl

@[simp, grind =] lemma cir_branchMeasure (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (cir c a b hc hb).branchMeasure = 0 := rfl

/-- `immMeasure` puts zero mass on $(-\infty, 0]$. -/
lemma immMeasure_Iic (P : CBIParams) : P.immMeasure (Iic 0) = 0 :=
  (isSubordinatorLevyMeasure_iff_Ioi.mp P.isSubordinator_imm).1

/-- `branchMeasure` puts zero mass on $(-\infty, 0]$. -/
lemma branchMeasure_Iic (P : CBIParams) : P.branchMeasure (Iic 0) = 0 :=
  P.isSpectrallyPositive_branch.2

/-- Bochner integrability of $y \mapsto \min(1, y)$ on $(0, \infty)$ under `P.immMeasure`. -/
lemma integrableOn_imm_min (P : CBIParams) :
    IntegrableOn (fun y : ℝ ↦ min 1 y) (Ioi 0) P.immMeasure := by
  refine ⟨(continuous_const.min continuous_id).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_).trans_lt
    (isSubordinatorLevyMeasure_iff_Ioi.mp P.isSubordinator_imm).2
  rw [Real.eNorm_eq_ofReal (le_min zero_le_one hy.le)]

/-- Bochner integrability of $y \mapsto \min(1, y^2)$ on $(0, \infty)$ under `P.branchMeasure`. -/
lemma integrableOn_branch_min (P : CBIParams) :
    IntegrableOn (fun y : ℝ ↦ min 1 (y ^ 2)) (Ioi 0) P.branchMeasure := by
  refine ⟨(continuous_const.min (continuous_id.pow 2)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_).trans_lt
    (isSpectrallyPositiveLevyMeasure_iff_Ioi.mp P.isSpectrallyPositive_branch).2
  rw [Real.eNorm_eq_ofReal (le_min zero_le_one (sq_nonneg y))]

/-- Finite `branchMeasure` mass of $(1, \infty)$. -/
lemma branchMeasure_Ioi_one_lt_top (P : CBIParams) : P.branchMeasure (Ioi 1) < ∞ := by
  have hsub : Ioi (1 : ℝ) ⊆ {y : ℝ | 1 ≤ ‖y‖} := fun y (hy : 1 < y) ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hy)]
    exact hy.le
  exact (measure_mono hsub).trans_lt (P.isSpectrallyPositive_branch.1.measure_norm_ge_lt_top
    zero_lt_one)

end CBIParams

/-- Exponential test function $e_\lambda(x) = e^{-\lambda x}$ for $\lambda, x \in \mathbb{R}$. -/
def expNegTest (lam x : ℝ) : ℝ := Real.exp (-lam * x)

/-- Definitional equality for `ProbabilityTheory.expNegTest`. -/
lemma expNegTest_def (lam : ℝ) : expNegTest lam = fun x ↦ Real.exp (-lam * x) := rfl

@[simp, grind =]
lemma expNegTest_apply (lam x : ℝ) : expNegTest lam x = Real.exp (-lam * x) := rfl

@[grind =]
lemma expNegTest_zero_left (x : ℝ) : expNegTest 0 x = 1 := by simp [expNegTest]

@[grind =]
lemma expNegTest_zero_right (lam : ℝ) : expNegTest lam 0 = 1 := by simp [expNegTest]

lemma contDiff_expNegTest (lam : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (expNegTest lam) := by
  rw [expNegTest_def]; fun_prop

lemma hasDerivAt_expNegTest (lam x : ℝ) :
    HasDerivAt (expNegTest lam) (-lam * expNegTest lam x) x :=
  (((hasDerivAt_id' x).const_mul (-lam)).exp).congr_deriv (by simp [expNegTest]; ring)

lemma deriv_expNegTest (lam x : ℝ) : deriv (expNegTest lam) x = -lam * expNegTest lam x :=
  (hasDerivAt_expNegTest lam x).deriv

lemma deriv_deriv_expNegTest (lam x : ℝ) :
    deriv (deriv (expNegTest lam)) x = lam ^ 2 * expNegTest lam x := by
  rw [show deriv (expNegTest lam) = fun y ↦ -lam * expNegTest lam y from
    funext (deriv_expNegTest lam)]
  exact ((hasDerivAt_expNegTest lam x).const_mul (-lam)).deriv.trans (by ring)

/-- Real linear span $\mathcal{E}_{\mathrm{ATS}} = \mathrm{span}_{\mathbb{R}}\{e_\lambda :
\lambda > 0\}$ of decaying exponential test functions. -/
def atsExpHull : Set (ℝ → ℝ) :=
  (Submodule.span ℝ (expNegTest '' Ioi (0 : ℝ)) : Set (ℝ → ℝ))

lemma atsExpHull_def :
    atsExpHull = (Submodule.span ℝ (expNegTest '' Ioi (0 : ℝ)) : Set (ℝ → ℝ)) := rfl

/-- Compactly supported $C^2(\mathbb{R})$ test functions. -/
def atsCompactC2 : Set (ℝ → ℝ) := {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ HasCompactSupport f}

lemma atsCompactC2_def :
    atsCompactC2 = {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ HasCompactSupport f} := rfl

@[simp, grind =]
lemma mem_atsCompactC2_iff {f : ℝ → ℝ} :
    f ∈ atsCompactC2 ↔ ContDiff ℝ 2 f ∧ HasCompactSupport f := Iff.rfl

/-- Filipović core $\mathcal{D}_{\mathrm{ATS}} = \mathcal{E}_{\mathrm{ATS}} \cup
C_c^2(\mathbb{R})$ for conservative CBI generators. -/
def atsTestDomain : Set (ℝ → ℝ) := atsExpHull ∪ atsCompactC2

lemma atsTestDomain_def : atsTestDomain = atsExpHull ∪ atsCompactC2 := rfl

@[simp, grind =]
lemma mem_atsTestDomain_iff {f : ℝ → ℝ} :
    f ∈ atsTestDomain ↔ f ∈ atsExpHull ∨ f ∈ atsCompactC2 := Iff.rfl

/-- Every decaying exponential $e_\lambda$ ($\lambda > 0$) belongs to `atsExpHull`. -/
lemma expNegTest_mem_atsExpHull {lam : ℝ} (hlam : 0 < lam) : expNegTest lam ∈ atsExpHull :=
  Submodule.subset_span ⟨lam, hlam, rfl⟩

/-- Every decaying exponential $e_\lambda$ ($\lambda > 0$) belongs to `atsTestDomain`. -/
lemma expNegTest_mem_atsTestDomain {lam : ℝ} (hlam : 0 < lam) :
    expNegTest lam ∈ atsTestDomain :=
  Or.inl (expNegTest_mem_atsExpHull hlam)

/-- Every function in `atsTestDomain` is $C^2$ on $\mathbb{R}$. -/
lemma contDiff_two_of_mem_atsTestDomain {f : ℝ → ℝ} (hf : f ∈ atsTestDomain) :
    ContDiff ℝ 2 f := by
  rcases hf with hexp | hc2
  · refine Submodule.span_induction (p := fun g _ ↦ ContDiff ℝ 2 g) ?_ contDiff_const
      (fun _ _ _ _ hg₁ hg₂ ↦ hg₁.add hg₂) (fun c _ _ hg ↦ hg.const_smul c) hexp
    rintro _ ⟨lam, _, rfl⟩; exact contDiff_expNegTest lam
  · exact hc2.1

/-- Every compactly supported $C^2(\mathbb{R})$ function belongs to $C^2_b(\mathbb{R})$. -/
lemma isContDiffTwoBounded_of_mem_atsCompactC2 {f : ℝ → ℝ} (hf : f ∈ atsCompactC2) :
    IsContDiffTwoBounded f := by
  obtain ⟨hf2, hsupp⟩ := hf
  have hdf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf2)).2.2
  have hsupp1 : HasCompactSupport (deriv f) := hsupp.deriv
  have hsupp2 : HasCompactSupport (deriv (deriv f)) := hsupp1.deriv
  obtain ⟨C₀, h₀⟩ := hsupp.exists_bound_of_continuous hf2.continuous
  obtain ⟨C₁, h₁⟩ := hsupp1.exists_bound_of_continuous hdf1.continuous
  obtain ⟨C₂, h₂⟩ := hsupp2.exists_bound_of_continuous (hdf1.continuous_deriv le_rfl)
  exact ⟨hf2, ⟨C₀, fun x ↦ by simpa [Real.norm_eq_abs] using h₀ x⟩,
    ⟨C₁, fun x ↦ by simpa [Real.norm_eq_abs] using h₁ x⟩,
    ⟨C₂, fun x ↦ by simpa [Real.norm_eq_abs] using h₂ x⟩⟩

/-- Filipović's conservative CBI infinitesimal generator $\mathcal{A}_P$:
$(\mathcal{A}_P f)(x) = c x f''(x) + (\beta x + \tilde{b}) f'(x) +
\int_{(0, \infty)} (f(x + y) - f(x))\,m(\mathrm{d}y) +
x \int_{(0, \infty)} (f(x + y) - f(x) - f'(x)(1 \wedge y))\,\mu(\mathrm{d}y)$. -/
def cbiGenerator (P : CBIParams) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  P.diffCoeff * x * deriv (deriv f) x + (P.linDrift * x + P.immDrift) * deriv f x +
    (∫ y in Ioi 0, (f (x + y) - f x) ∂P.immMeasure) +
    x * ∫ y in Ioi 0, (f (x + y) - f x - deriv f x * min 1 y) ∂P.branchMeasure

/-- Definitional equality for `ProbabilityTheory.cbiGenerator`. -/
lemma cbiGenerator_def (P : CBIParams) (f : ℝ → ℝ) (x : ℝ) :
    cbiGenerator P f x =
      P.diffCoeff * x * deriv (deriv f) x + (P.linDrift * x + P.immDrift) * deriv f x +
        (∫ y in Ioi 0, (f (x + y) - f x) ∂P.immMeasure) +
        x * ∫ y in Ioi 0, (f (x + y) - f x - deriv f x * min 1 y) ∂P.branchMeasure := rfl

@[simp, grind =]
lemma cbiGenerator_deterministic (a b : ℝ) (hb : 0 ≤ b) (f : ℝ → ℝ) (x : ℝ) :
    cbiGenerator (CBIParams.deterministic a b hb) f x = (a * x + b) * deriv f x := by
  simp [cbiGenerator, CBIParams.deterministic]

/-- Branching characteristic mechanism $\mathcal{R}_P(\lambda) = -c \lambda^2 + \beta \lambda +
\int_{(0, \infty)} (1 - e^{-\lambda y} - \lambda(1 \wedge y))\,\mu(\mathrm{d}y)$. -/
def CBIParams.branchingMechanism (P : CBIParams) (lam : ℝ) : ℝ :=
  -P.diffCoeff * lam ^ 2 + P.linDrift * lam +
    ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂P.branchMeasure

lemma CBIParams.branchingMechanism_def (P : CBIParams) (lam : ℝ) :
    P.branchingMechanism lam =
      -P.diffCoeff * lam ^ 2 + P.linDrift * lam +
        ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂P.branchMeasure := rfl

/-- Immigration characteristic mechanism $\mathcal{F}_P(\lambda) = \tilde{b} \lambda +
\int_{(0, \infty)} (1 - e^{-\lambda y})\,m(\mathrm{d}y)$. -/
def CBIParams.immigrationMechanism (P : CBIParams) (lam : ℝ) : ℝ :=
  P.immDrift * lam + ∫ y in Ioi 0, (1 - Real.exp (-lam * y)) ∂P.immMeasure

lemma CBIParams.immigrationMechanism_def (P : CBIParams) (lam : ℝ) :
    P.immigrationMechanism lam =
      P.immDrift * lam + ∫ y in Ioi 0, (1 - Real.exp (-lam * y)) ∂P.immMeasure := rfl

/-! ### Kernel estimates, exponential eigenstructure, and linear-compensation rewrites -/

section MechanismProperties

private lemma exp_neg_sub_one_add_nonneg {u : ℝ} : 0 ≤ Real.exp (-u) - 1 + u := by
  linarith [Real.add_one_le_exp (-u)]

private lemma exp_neg_sub_one_add_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) - 1 + u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - (1 - Real.exp (-t))) t := fun t ↦ by
    have h1 := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (show 2 * t ^ (2 - 1) / 2 = t by ring)
    have h2 := ((((hasDerivAt_id' t).neg.exp).sub_const 1).add (hasDerivAt_id' t)).congr_deriv
      (show Real.exp (-t) * -1 + 1 = -Real.exp (-t) + 1 by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have hle := hmono (mem_Ici.mpr le_rfl) hu hu
  rw [hg0] at hle; dsimp only [g] at hle; linarith

private lemma one_sub_exp_neg_mul_bounds {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 < y) :
    0 ≤ 1 - Real.exp (-lam * y) ∧ 1 - Real.exp (-lam * y) ≤ max lam 1 * min 1 y := by
  have h1 : 0 ≤ 1 - Real.exp (-lam * y) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  refine ⟨h1, ?_⟩
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_right hy1]
    have hlin : 1 - Real.exp (-lam * y) ≤ lam * y := by
      linarith [Real.add_one_le_exp (-lam * y)]
    exact hlin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le)
  · rw [min_eq_left hy1, mul_one]
    have hle1 : 1 - Real.exp (-lam * y) ≤ 1 := by linarith [Real.exp_pos (-lam * y)]
    exact hle1.trans (le_max_right _ _)

private lemma abs_branchingKernel_le {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 < y) :
    |1 - Real.exp (-lam * y) - lam * min 1 y| ≤ (lam ^ 2 / 2 + lam + 1) * min 1 (y ^ 2) := by
  rcases le_total y 1 with hy1 | hy1
  · have hy2 : y ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hy1, min_eq_right hy2]
    have hnn : 0 ≤ Real.exp (-lam * y) - 1 + lam * y := by
      simpa [neg_mul] using exp_neg_sub_one_add_nonneg (u := lam * y)
    have hbd : Real.exp (-lam * y) - 1 + lam * y ≤ (lam * y) ^ 2 / 2 := by
      simpa [neg_mul] using exp_neg_sub_one_add_le_half_sq (mul_nonneg hlam hy.le)
    rw [show 1 - Real.exp (-lam * y) - lam * y = -(Real.exp (-lam * y) - 1 + lam * y) by ring,
      abs_neg, abs_of_nonneg hnn]
    nlinarith [sq_nonneg y]
  · have hy2 : 1 ≤ y ^ 2 := by nlinarith
    rw [min_eq_left hy1, min_eq_left hy2, mul_one, mul_one]
    have h01 : 0 ≤ 1 - Real.exp (-lam * y) ∧ 1 - Real.exp (-lam * y) ≤ 1 :=
      ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
        by linarith [Real.exp_pos (-lam * y)]⟩
    have habs : |1 - Real.exp (-lam * y) - lam| ≤ 1 + lam := by
      rw [abs_le]; constructor <;> linarith [h01.1, h01.2]
    nlinarith [sq_nonneg lam]

namespace CBIParams

/-- Integrability of $y \mapsto 1 - e^{-\lambda y}$ on $(0, \infty)$ under `P.immMeasure` for
$\lambda \ge 0$. -/
theorem integrableOn_one_sub_exp (P : CBIParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (fun y : ℝ ↦ 1 - Real.exp (-lam * y)) (Ioi 0) P.immMeasure := by
  refine (P.integrableOn_imm_min.const_mul (max lam 1)).mono'
    ((continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hb := one_sub_exp_neg_mul_bounds hlam hy
  rw [Real.norm_of_nonneg hb.1]; exact hb.2

/-- Integrability of the branching kernel $y \mapsto 1 - e^{-\lambda y} - \lambda \min(1, y)$ on
$(0, \infty)$ under `P.branchMeasure` for $\lambda \ge 0$. -/
theorem integrableOn_branchingKernel (P : CBIParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (fun y : ℝ ↦ 1 - Real.exp (-lam * y) - lam * min 1 y)
      (Ioi 0) P.branchMeasure := by
  refine (P.integrableOn_branch_min.const_mul (lam ^ 2 / 2 + lam + 1)).mono'
    (((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (continuous_const.min continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs]; exact abs_branchingKernel_le hlam hy

/-- Integrability of the immigration difference $y \mapsto f(x + y) - f(x)$ on $(0, \infty)$ under
`P.immMeasure` for $f \in C^2_b(\mathbb{R})$. -/
theorem integrableOn_imm_diff_of_c2b (P : CBIParams) {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f)
    (x : ℝ) : IntegrableOn (fun y : ℝ ↦ f (x + y) - f x) (Ioi 0) P.immMeasure := by
  obtain ⟨hf2, ⟨C₀, h₀⟩, ⟨C₁, h₁⟩, _⟩ := hf
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (h₀ 0)
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
  have hdf : Differentiable ℝ f := (hf2.of_le one_le_two).differentiable one_ne_zero
  refine (P.integrableOn_imm_min.const_mul (max C₁ (2 * C₀))).mono'
    (((hf2.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  rw [Real.norm_eq_abs]
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_right hy1]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc x (x + y))
      (fun z _ ↦ hdf z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using h₁ z) (convex_Icc _ _)
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hy0] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0.le)
  · rw [min_eq_left hy1, mul_one]
    have hbd : |f (x + y) - f x| ≤ 2 * C₀ := by
      linarith [abs_sub (f (x + y)) (f x), h₀ (x + y), h₀ x]
    exact hbd.trans (le_max_right _ _)

/-- Integrability of the compensated branching difference
$y \mapsto f(x + y) - f(x) - f'(x)\min(1, y)$ on $(0, \infty)$ under `P.branchMeasure` for
$f \in C^2_b(\mathbb{R})$. -/
theorem integrableOn_branch_diff_of_c2b (P : CBIParams) {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f)
    (x : ℝ) : IntegrableOn (fun y : ℝ ↦ f (x + y) - f x - deriv f x * min 1 y)
      (Ioi 0) P.branchMeasure := by
  obtain ⟨hf2, ⟨C₀, h₀⟩, ⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩ := hf
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (h₀ 0)
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0)
  have hdf : Differentiable ℝ f := (hf2.of_le one_le_two).differentiable one_ne_zero
  have hdf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf2)).2.2
  have hddf : Differentiable ℝ (deriv f) := hdf1.differentiable one_ne_zero
  refine (P.integrableOn_branch_min.const_mul (C₂ + C₁ + 2 * C₀)).mono'
    ((((hf2.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub
      (continuous_const.mul (continuous_const.min continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  rw [Real.norm_eq_abs]
  rcases le_total y 1 with hy1 | hy1
  · have hy2 : y ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hy1, min_eq_right hy2]
    let g : ℝ → ℝ := fun u ↦ f (x + u) - f x - deriv f x * u
    have hg_diff : ∀ u, HasDerivAt g (deriv f (x + u) - deriv f x) u := fun u ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ f (x + r)) (deriv f (x + u)) u :=
        ((hdf (x + u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_add x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun r : ℝ ↦ deriv f x * r) (deriv f x) u :=
        ((hasDerivAt_id' u).const_mul (deriv f x)).congr_deriv (by ring)
      exact (h1.sub_const (f x)).sub h2
    have hg_lip : ∀ u ∈ Icc 0 y, ‖deriv g u‖ ≤ C₂ * y := fun u hu ↦ by
      rw [(hg_diff u).deriv, Real.norm_eq_abs]
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc x (x + u))
        (fun z _ ↦ hddf z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using h₂ z) (convex_Icc _ _)
        (left_mem_Icc.mpr (by linarith [hu.1])) (right_mem_Icc.mpr (by linarith [hu.1]))
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hu.1] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hu.2 hC₂)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 y)
      (fun u _ ↦ (hg_diff u).differentiableAt) hg_lip (convex_Icc _ _)
      (left_mem_Icc.mpr hy0.le) (right_mem_Icc.mpr hy0.le)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0] at hmvt
    dsimp only [g] at hmvt
    nlinarith [sq_nonneg y]
  · have hy2 : 1 ≤ y ^ 2 := by nlinarith
    rw [min_eq_left hy1, min_eq_left hy2, mul_one, mul_one]
    have hbd1 : |f (x + y) - f x| ≤ 2 * C₀ := by
      linarith [abs_sub (f (x + y)) (f x), h₀ (x + y), h₀ x]
    have hbd2 : |f (x + y) - f x - deriv f x| ≤ 2 * C₀ + C₁ :=
      (abs_sub _ _).trans (add_le_add hbd1 (h₁ x))
    linarith

@[simp, grind =]
theorem branchingMechanism_zero (P : CBIParams) : P.branchingMechanism 0 = 0 := by
  simp [branchingMechanism]

@[simp, grind =]
theorem immigrationMechanism_zero (P : CBIParams) : P.immigrationMechanism 0 = 0 := by
  simp [immigrationMechanism]

@[simp, grind =]
theorem branchingMechanism_deterministic (a b : ℝ) (hb : 0 ≤ b) (lam : ℝ) :
    (deterministic a b hb).branchingMechanism lam = a * lam := by
  simp [branchingMechanism, deterministic]

@[simp, grind =]
theorem immigrationMechanism_deterministic (a b : ℝ) (hb : 0 ≤ b) (lam : ℝ) :
    (deterministic a b hb).immigrationMechanism lam = b * lam := by
  simp [immigrationMechanism, deterministic]

@[simp, grind =]
theorem branchingMechanism_cir (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (lam : ℝ) :
    (cir c a b hc hb).branchingMechanism lam = -c * lam ^ 2 + a * lam := by
  simp [branchingMechanism, cir]

@[simp, grind =]
theorem immigrationMechanism_cir (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (lam : ℝ) :
    (cir c a b hc hb).immigrationMechanism lam = b * lam := by
  simp [immigrationMechanism, cir]

/-- Nonnegativity of `P.immigrationMechanism` on $[0, \infty)$. -/
theorem immigrationMechanism_nonneg (P : CBIParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ P.immigrationMechanism lam := by
  rw [immigrationMechanism_def]
  refine add_nonneg (mul_nonneg P.immDrift_nonneg hlam) (setIntegral_nonneg measurableSet_Ioi ?_)
  intro y hy; exact (one_sub_exp_neg_mul_bounds hlam hy).1

/-- Monotonicity of `P.immigrationMechanism` on $[0, \infty)$. -/
theorem immigrationMechanism_mono (P : CBIParams) :
    MonotoneOn P.immigrationMechanism (Ici 0) := by
  intro u hu v hv huv
  rw [immigrationMechanism_def, immigrationMechanism_def]
  refine add_le_add (mul_le_mul_of_nonneg_left huv P.immDrift_nonneg) ?_
  refine setIntegral_mono_on (P.integrableOn_one_sub_exp hu) (P.integrableOn_one_sub_exp hv)
    measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 < y := hy
  have hle : -v * y ≤ -u * y := by nlinarith
  linarith [Real.exp_le_exp.mpr hle]

/-- Continuity of `P.immigrationMechanism` on $[0, \infty)$. -/
theorem continuousOn_immigrationMechanism (P : CBIParams) :
    ContinuousOn P.immigrationMechanism (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨lam₀, hlam₀⟩ ↦ ?_
  let M : ℝ := lam₀ + 1
  have hnhds : {u : Ici (0 : ℝ) | (u : ℝ) < M} ∈ 𝓝 ⟨lam₀, hlam₀⟩ :=
    (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds (by simp [M])
  have hint : ContinuousAt (fun u : Ici (0 : ℝ) ↦
      ∫ y in Ioi 0, (1 - Real.exp (-(u : ℝ) * y)) ∂P.immMeasure) ⟨lam₀, hlam₀⟩ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := fun y ↦ max M 1 * min 1 y)
      (Eventually.of_forall fun u ↦ by fun_prop) ?_
      (P.integrableOn_imm_min.const_mul (max M 1))
      (ae_of_all _ fun y ↦ by fun_prop)
    filter_upwards [hnhds] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hb := one_sub_exp_neg_mul_bounds u.property hy
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2.trans (mul_le_mul_of_nonneg_right (max_le_max_right 1 (le_of_lt hu))
      (le_min zero_le_one (show (0 : ℝ) < y from hy).le))
  exact (continuous_const.mul continuous_subtypeVal).continuousAt.add hint

/-- Continuity of `P.branchingMechanism` on $[0, \infty)$. -/
theorem continuousOn_branchingMechanism (P : CBIParams) :
    ContinuousOn P.branchingMechanism (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨lam₀, hlam₀⟩ ↦ ?_
  let M : ℝ := lam₀ + 1
  have hnhds : {u : Ici (0 : ℝ) | (u : ℝ) < M} ∈ 𝓝 ⟨lam₀, hlam₀⟩ :=
    (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds (by simp [M])
  have hint : ContinuousAt (fun u : Ici (0 : ℝ) ↦
      ∫ y in Ioi 0, (1 - Real.exp (-(u : ℝ) * y) - (u : ℝ) * min 1 y) ∂P.branchMeasure)
      ⟨lam₀, hlam₀⟩ := by
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun y ↦ (M ^ 2 / 2 + M + 1) * min 1 (y ^ 2))
      (Eventually.of_forall fun u ↦ by fun_prop) ?_
      (P.integrableOn_branch_min.const_mul (M ^ 2 / 2 + M + 1))
      (ae_of_all _ fun y ↦ by fun_prop)
    filter_upwards [hnhds] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu0 : 0 ≤ (u : ℝ) := u.property
    have huM : (u : ℝ) ≤ M := le_of_lt hu
    rw [Real.norm_eq_abs]
    exact (abs_branchingKernel_le hu0 hy).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (le_min zero_le_one (sq_nonneg y)))
  have hpoly : ContinuousAt (fun u : Ici (0 : ℝ) ↦
      -P.diffCoeff * (u : ℝ) ^ 2 + P.linDrift * (u : ℝ)) ⟨lam₀, hlam₀⟩ := by fun_prop
  exact hpoly.add hint

/-- Linear upper bound on `P.branchingMechanism` on $[0, \infty)$:
$\mathcal{R}_P(\lambda) \le \beta \lambda + \mu((1, \infty))$. -/
theorem branchingMechanism_le_linear (P : CBIParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.branchingMechanism lam ≤ P.linDrift * lam + (P.branchMeasure (Ioi 1)).toReal := by
  rw [branchingMechanism_def]
  have hquad : -P.diffCoeff * lam ^ 2 ≤ 0 := by nlinarith [P.diffCoeff_nonneg, sq_nonneg lam]
  have h1_fin : IsFiniteMeasure (P.branchMeasure.restrict (Ioi 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.branchMeasure_Ioi_one_lt_top⟩
  have hdom : IntegrableOn ((Ioi (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) (Ioi 0) P.branchMeasure := by
    change Integrable ((Ioi (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) (P.branchMeasure.restrict (Ioi 0))
    rw [integrable_indicator_iff measurableSet_Ioi]
    change Integrable (fun _ ↦ (1 : ℝ)) ((P.branchMeasure.restrict (Ioi 0)).restrict (Ioi 1))
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]
    exact integrable_const 1
  have hint_le : ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂P.branchMeasure ≤
      ∫ y in Ioi 0, (Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) y ∂P.branchMeasure := by
    refine setIntegral_mono_on (P.integrableOn_branchingKernel hlam) hdom measurableSet_Ioi
      fun y _ ↦ ?_
    rcases le_or_gt y 1 with hy1 | hy1
    · rw [min_eq_right hy1, indicator_of_notMem (not_lt.mpr hy1)]
      linarith [Real.add_one_le_exp (-lam * y)]
    · rw [min_eq_left hy1.le, indicator_of_mem hy1, mul_one]
      linarith [Real.exp_pos (-lam * y)]
  have hind_eq : ∫ y in Ioi 0, (Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) y ∂P.branchMeasure =
      (P.branchMeasure (Ioi 1)).toReal := by
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one), integral_const, smul_eq_mul,
      mul_one, Measure.real_def, Measure.restrict_apply_univ]
  linarith

end CBIParams

/-- Exact eigenfunction action of `cbiGenerator` on exponential test functions $e_\lambda$:
$(\mathcal{A}_P e_\lambda)(x) = -(\mathcal{R}_P(\lambda) x + \mathcal{F}_P(\lambda))
e^{-\lambda x}$. -/
theorem cbiGenerator_expNegTest (P : CBIParams) (lam x : ℝ) :
    cbiGenerator P (expNegTest lam) x =
      -(P.branchingMechanism lam * x + P.immigrationMechanism lam) * expNegTest lam x := by
  rw [cbiGenerator_def, deriv_expNegTest, deriv_deriv_expNegTest]
  have himm : ∫ y in Ioi 0, (expNegTest lam (x + y) - expNegTest lam x) ∂P.immMeasure =
      -expNegTest lam x * ∫ y in Ioi 0, (1 - Real.exp (-lam * y)) ∂P.immMeasure := by
    have hcongr : ∀ y, expNegTest lam (x + y) - expNegTest lam x =
        -expNegTest lam x * (1 - Real.exp (-lam * y)) := fun y ↦ by
      simp only [expNegTest_apply, mul_add, Real.exp_add]; ring
    simp_rw [hcongr, integral_const_mul]
  have hbr : ∫ y in Ioi 0,
      (expNegTest lam (x + y) - expNegTest lam x - (-lam * expNegTest lam x) * min 1 y)
        ∂P.branchMeasure =
      -expNegTest lam x *
        ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂P.branchMeasure := by
    have hcongr : ∀ y,
        expNegTest lam (x + y) - expNegTest lam x - (-lam * expNegTest lam x) * min 1 y =
          -expNegTest lam x * (1 - Real.exp (-lam * y) - lam * min 1 y) := fun y ↦ by
      simp only [expNegTest_apply, mul_add, Real.exp_add]; ring
    simp_rw [hcongr, integral_const_mul]
  rw [himm, hbr, CBIParams.branchingMechanism_def, CBIParams.immigrationMechanism_def]
  ring

/-- Integrability and evaluation of $y \mapsto y - \min(1, y)$ on $(0, \infty)$ under
`P.branchMeasure` when `P.branchMeasure` integrates $y$ on $(1, \infty)$. -/
theorem CBIParams.integrableOn_branch_sub_min (P : CBIParams)
    (hmom : IntegrableOn (fun y : ℝ ↦ y) (Ioi 1) P.branchMeasure) :
    IntegrableOn (fun y : ℝ ↦ y - min 1 y) (Ioi 0) P.branchMeasure ∧
      ∫ y in Ioi 0, (y - min 1 y) ∂P.branchMeasure =
        ∫ y in Ioi 1, (y - 1) ∂P.branchMeasure := by
  have h1_fin : IsFiniteMeasure (P.branchMeasure.restrict (Ioi 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.branchMeasure_Ioi_one_lt_top⟩
  have heq : EqOn (fun y : ℝ ↦ y - min 1 y)
      ((Ioi (1 : ℝ)).indicator fun y ↦ y - 1) (Ioi 0) := fun y _ ↦ by
    rcases le_or_gt y 1 with hy1 | hy1
    · simp [min_eq_right hy1, not_lt.mpr hy1]
    · simp [min_eq_left hy1.le, hy1]
  have hind : IntegrableOn ((Ioi (1 : ℝ)).indicator fun y ↦ y - 1) (Ioi 0) P.branchMeasure := by
    change Integrable ((Ioi (1 : ℝ)).indicator fun y ↦ y - 1) (P.branchMeasure.restrict (Ioi 0))
    rw [integrable_indicator_iff measurableSet_Ioi]
    change Integrable (fun y ↦ y - 1) ((P.branchMeasure.restrict (Ioi 0)).restrict (Ioi 1))
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]
    exact hmom.sub (integrable_const 1)
  refine ⟨hind.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]

/-- Linear-compensation rewrite of `P.branchingMechanism` when `P.branchMeasure` integrates $y$
on $(1, \infty)$. -/
theorem CBIParams.branchingMechanism_eq_linearComp (P : CBIParams)
    (hmom : IntegrableOn (fun y : ℝ ↦ y) (Ioi 1) P.branchMeasure) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.branchingMechanism lam =
      -P.diffCoeff * lam ^ 2 +
        (P.linDrift + ∫ y in Ioi 1, (y - 1) ∂P.branchMeasure) * lam -
        ∫ y in Ioi 0, (Real.exp (-lam * y) - 1 + lam * y) ∂P.branchMeasure := by
  obtain ⟨hdiff_int, hdiff_val⟩ := P.integrableOn_branch_sub_min hmom
  have hint_eq : ∫ y in Ioi 0, (Real.exp (-lam * y) - 1 + lam * y) ∂P.branchMeasure =
      lam * (∫ y in Ioi 1, (y - 1) ∂P.branchMeasure) -
        ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂P.branchMeasure := by
    have heq : (fun y : ℝ ↦ Real.exp (-lam * y) - 1 + lam * y) =
        fun y ↦ lam * (y - min 1 y) - (1 - Real.exp (-lam * y) - lam * min 1 y) :=
      funext fun y ↦ by ring
    rw [heq, integral_sub (hdiff_int.const_mul lam) (P.integrableOn_branchingKernel hlam),
      integral_const_mul, hdiff_val]
  rw [CBIParams.branchingMechanism_def, hint_eq]; ring

/-- Linear-compensation rewrite of `cbiGenerator` on $C^2_b(\mathbb{R})$ when `P.branchMeasure`
integrates $y$ on $(1, \infty)$. -/
theorem cbiGenerator_eq_linearComp (P : CBIParams)
    (hmom : IntegrableOn (fun y : ℝ ↦ y) (Ioi 1) P.branchMeasure) {f : ℝ → ℝ}
    (hf : IsContDiffTwoBounded f) (x : ℝ) :
    cbiGenerator P f x =
      P.diffCoeff * x * deriv (deriv f) x +
        ((P.linDrift + ∫ y in Ioi 1, (y - 1) ∂P.branchMeasure) * x + P.immDrift) * deriv f x +
        (∫ y in Ioi 0, (f (x + y) - f x) ∂P.immMeasure) +
        x * ∫ y in Ioi 0, (f (x + y) - f x - deriv f x * y) ∂P.branchMeasure := by
  obtain ⟨hdiff_int, hdiff_val⟩ := P.integrableOn_branch_sub_min hmom
  have heq : (fun y : ℝ ↦ f (x + y) - f x - deriv f x * y) =
      fun y ↦ (f (x + y) - f x - deriv f x * min 1 y) - deriv f x * (y - min 1 y) :=
    funext fun y ↦ by ring
  rw [heq, integral_sub (P.integrableOn_branch_diff_of_c2b hf x)
    (hdiff_int.const_mul (deriv f x)), integral_const_mul, hdiff_val, cbiGenerator_def]
  ring

end MechanismProperties

/-! ### Uniqueness of admissible CBI parameters from generator action -/

section ParameterUniqueness

/-- Uniqueness of Borel measures concentrated on $(0, \infty)$ from equality of exponentially
weighted integrals $\int_{(0, \infty)} e^{-n y} w(y)\,\nu_i(\mathrm{d}y)$ ($n \in \mathbb{N}$) for
a positive continuous weight $w \in L^1((0, \infty); \nu_i)$. -/
theorem measure_eq_of_Iic_zero_of_weighted_laplace_eq {ν₁ ν₂ : Measure ℝ}
    (h1 : ν₁ (Iic 0) = 0) (h2 : ν₂ (Iic 0) = 0) {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ y > 0, 0 < w y)
    (hfin₁ : IntegrableOn w (Ioi 0) ν₁) (hfin₂ : IntegrableOn w (Ioi 0) ν₂)
    (hlap : ∀ n : ℕ, ∫ y in Ioi 0, Real.exp (-(n : ℝ) * y) * w y ∂ν₁ =
      ∫ y in Ioi 0, Real.exp (-(n : ℝ) * y) * w y ∂ν₂) : ν₁ = ν₂ := by
  let fw : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y)
  let fwinv : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((w y)⁻¹)
  have hfw : Measurable fw := hw_cont.measurable.ennreal_ofReal
  have hfwinv : Measurable fwinv := hw_cont.measurable.inv.ennreal_ofReal
  let ρ₁ : Measure ℝ := (ν₁.restrict (Ioi 0)).withDensity fw
  let ρ₂ : Measure ℝ := (ν₂.restrict (Ioi 0)).withDensity fw
  have hρ₁_fin : IsFiniteMeasure ρ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono_ae ?_).trans_lt hfin₁.hasFiniteIntegral
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.eNorm_eq_ofReal (hw_pos y hy).le]⟩
  have hρ₂_fin : IsFiniteMeasure ρ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono_ae ?_).trans_lt hfin₂.hasFiniteIntegral
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.eNorm_eq_ofReal (hw_pos y hy).le]⟩
  have hμ_eq : ρ₁.map Real.toNNReal = ρ₂.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
    have hconv : ∀ (ν : Measure ℝ),
        ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ))
          ∂(((ν.restrict (Ioi 0)).withDensity fw).map Real.toNNReal) =
        ∫ y in Ioi 0, Real.exp (-(n : ℝ) * y) * w y ∂ν := fun ν ↦ by
      have hexp_sm : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-(n : ℝ) * (x : ℝ)))
          (((ν.restrict (Ioi 0)).withDensity fw).map Real.toNNReal) :=
        (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-(n : ℝ) * (x : ℝ))).aestronglyMeasurable
      have hfin_ae : ∀ᵐ y ∂(ν.restrict (Ioi 0)), fw y < ∞ :=
        ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
      rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hexp_sm,
        integral_withDensity_eq_integral_toReal_smul hfw hfin_ae]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_pos y hy0).le, Real.coe_toNNReal y hy0.le,
        mul_comm]
    exact (hconv ν₁).trans ((hlap n).trans (hconv ν₂).symm)
  have hρ_eq : ρ₁ = ρ₂ := by
    have hmap_coe : ∀ (ν : Measure ℝ),
        (((ν.restrict (Ioi 0)).withDensity fw).map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) =
        (ν.restrict (Ioi 0)).withDensity fw := fun ν ↦ by
      rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
      refine (Measure.map_congr ?_).trans Measure.map_id
      have hs : MeasurableSet {a : ℝ | ¬ ((a.toNNReal : ℝ≥0) : ℝ) = a} :=
        (measurableSet_eq_fun
          (NNReal.continuous_coe.comp continuous_real_toNNReal).measurable measurable_id).compl
      change ∀ᵐ a ∂((ν.restrict (Ioi 0)).withDensity fw), ((a.toNNReal : ℝ≥0) : ℝ) = a
      rw [ae_iff, withDensity_apply _ hs]
      refine setLIntegral_measure_zero _ _ ?_
      rw [Measure.restrict_apply' measurableSet_Ioi]
      refine measure_mono_null (fun y hy ↦ ?_) (measure_empty (μ := ν))
      exact absurd (Real.coe_toNNReal y (show (0 : ℝ) < y from hy.2).le) hy.1
    exact (hmap_coe ν₁).symm.trans (congrArg (Measure.map ((↑) : ℝ≥0 → ℝ)) hμ_eq |>.trans
      (hmap_coe ν₂))
  have hrest_eq : ν₁.restrict (Ioi 0) = ν₂.restrict (Ioi 0) := by
    have hcancel : ∀ (ν : Measure ℝ),
        (((ν.restrict (Ioi 0)).withDensity fw).withDensity fwinv) = ν.restrict (Ioi 0) :=
      fun ν ↦ by
        rw [← withDensity_mul _ hfw hfwinv]
        refine (withDensity_congr_ae ?_).trans withDensity_one
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        dsimp only [Pi.mul_apply, Pi.one_apply, fw, fwinv]
        rw [← ENNReal.ofReal_mul (hw_pos y hy).le, mul_inv_cancel₀ (hw_pos y hy).ne',
          ENNReal.ofReal_one]
    exact (hcancel ν₁).symm.trans (congrArg (fun m ↦ m.withDensity fwinv) hρ_eq |>.trans
      (hcancel ν₂))
  have huniv : ∀ (ν : Measure ℝ), ν (Iic 0) = 0 → ν = ν.restrict (Ioi 0) := fun ν h0 ↦ by
    ext s hs
    rw [Measure.restrict_apply hs]
    have hdecomp : s = (s ∩ Ioi 0) ∪ (s ∩ Iic 0) := by
      ext x; simp only [mem_inter_iff, mem_union, mem_Ioi, mem_Iic]
      exact ⟨fun hx ↦ (lt_or_ge 0 x).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (s ∩ Ioi (0 : ℝ)) (s ∩ Iic 0) :=
      disjoint_left.mpr fun _ (hx1 : _ ∈ s ∩ Ioi 0) (hx2 : _ ∈ s ∩ Iic 0) ↦
        not_lt_of_ge hx2.2 hx1.2
    conv_lhs => rw [hdecomp]
    rw [measure_union hdisj (hs.inter measurableSet_Iic),
      measure_mono_null inter_subset_right h0, add_zero]
  rw [huniv ν₁ h1, huniv ν₂ h2, hrest_eq]

private lemma tendsto_div_immigrationMechanism_atTop (P : CBIParams) :
    Tendsto (fun n : ℕ ↦ P.immigrationMechanism ((n : ℝ) + 1) / ((n : ℝ) + 1))
      atTop (𝓝 P.immDrift) := by
  have hrewrite : ∀ n : ℕ, P.immigrationMechanism ((n : ℝ) + 1) / ((n : ℝ) + 1) =
      P.immDrift + ∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 1) * y)) / ((n : ℝ) + 1)
        ∂P.immMeasure := fun n ↦ by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [CBIParams.immigrationMechanism_def, add_div, mul_div_cancel_right₀ _ hn,
      ← integral_div]
  simp_rw [hrewrite]
  suffices h0 : Tendsto (fun n : ℕ ↦
      ∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 1) * y)) / ((n : ℝ) + 1) ∂P.immMeasure)
      atTop (𝓝 0) by simpa using h0.const_add P.immDrift
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (y : ℝ) ↦ (1 - Real.exp (-((n : ℝ) + 1) * y)) / ((n : ℝ) + 1))
    (f := fun _ ↦ (0 : ℝ)) (bound := fun y ↦ min 1 y)
    (fun _ ↦ by fun_prop) P.integrableOn_imm_min
    (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hn0 : 0 < (n : ℝ) + 1 := by positivity
      have hb := one_sub_exp_neg_mul_bounds hn0.le hy
      rw [Real.norm_of_nonneg (div_nonneg hb.1 hn0.le), div_le_iff₀ hn0]
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_right hy1]
        linarith [Real.add_one_le_exp (-((n : ℝ) + 1) * y)]
      · rw [min_eq_left hy1, one_mul]
        linarith [Real.exp_pos (-((n : ℝ) + 1) * y), Nat.cast_nonneg (α := ℝ) n])
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      refine squeeze_zero (fun n ↦ div_nonneg
        (one_sub_exp_neg_mul_bounds (by positivity) hy).1 (by positivity))
        (fun n ↦ div_le_div_of_nonneg_right
          (by linarith [Real.exp_pos (-((n : ℝ) + 1) * y)] :
            1 - Real.exp (-((n : ℝ) + 1) * y) ≤ 1) (by positivity))
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rwa [integral_zero] at hlim

private lemma tendsto_div_sq_branchingMechanism_atTop (P : CBIParams) :
    Tendsto (fun n : ℕ ↦ P.branchingMechanism ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)
      atTop (𝓝 (-P.diffCoeff)) := by
  have hrewrite : ∀ n : ℕ, P.branchingMechanism ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 =
      -P.diffCoeff + P.linDrift * (1 / ((n : ℝ) + 1)) +
        ∫ y in Ioi 0,
          (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y) / ((n : ℝ) + 1) ^ 2
          ∂P.branchMeasure := fun n ↦ by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [CBIParams.branchingMechanism_def, add_div, add_div, ← integral_div]
    congr 1; field_simp
  simp_rw [hrewrite]
  have hlin : Tendsto (fun n : ℕ ↦ -P.diffCoeff + P.linDrift * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (-P.diffCoeff)) := by
    simpa using (tendsto_const_nhds (x := -P.diffCoeff)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul P.linDrift)
  suffices h0 : Tendsto (fun n : ℕ ↦ ∫ y in Ioi 0,
      (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y) / ((n : ℝ) + 1) ^ 2
      ∂P.branchMeasure) atTop (𝓝 0) by simpa using hlin.add h0
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (y : ℝ) ↦
      (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y) / ((n : ℝ) + 1) ^ 2)
    (f := fun _ ↦ (0 : ℝ)) (bound := fun y ↦ 2 * min 1 (y ^ 2))
    (fun _ ↦ by fun_prop) (P.integrableOn_branch_min.const_mul 2)
    (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      let lam : ℝ := (n : ℝ) + 1
      have hlam1 : 1 ≤ lam := by simp [lam]
      have hlam2 : 0 < lam ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam2, div_le_iff₀ hlam2]
      rcases le_total y 1 with hy1 | hy1
      · have hy2 : y ^ 2 ≤ 1 := by nlinarith
        rw [min_eq_right hy1, min_eq_right hy2]
        have hnn : 0 ≤ Real.exp (-lam * y) - 1 + lam * y := by
          simpa [neg_mul] using exp_neg_sub_one_add_nonneg (u := lam * y)
        have hbd : Real.exp (-lam * y) - 1 + lam * y ≤ (lam * y) ^ 2 / 2 := by
          simpa [neg_mul] using exp_neg_sub_one_add_le_half_sq (mul_nonneg (by positivity) hy0.le)
        rw [show 1 - Real.exp (-lam * y) - lam * y = -(Real.exp (-lam * y) - 1 + lam * y) by ring,
          abs_neg, abs_of_nonneg hnn]
        nlinarith [sq_nonneg (lam * y)]
      · have hy2 : 1 ≤ y ^ 2 := by nlinarith
        rw [min_eq_left hy1, min_eq_left hy2, mul_one, mul_one]
        have h01 : 0 ≤ 1 - Real.exp (-lam * y) ∧ 1 - Real.exp (-lam * y) ≤ 1 :=
          ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
            by linarith [Real.exp_pos (-lam * y)]⟩
        have habs : |1 - Real.exp (-lam * y) - lam| ≤ 1 + lam := by
          rw [abs_le]; constructor <;> linarith [h01.1, h01.2]
        nlinarith)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hmaj : Tendsto (fun n : ℕ ↦ (y + 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (y + 2)
        rwa [mul_zero] at h0
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
      let lam : ℝ := (n : ℝ) + 1
      have hlam1 : 1 ≤ lam := by simp [lam]
      have hlam0 : 0 < lam := by positivity
      have hlam2 : 0 < lam ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam2, show (y + 2) * (1 / lam) = (y + 2) / lam
        by ring, div_le_div_iff₀ hlam2 hlam0]
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_right hy1]
        have hnn : 0 ≤ Real.exp (-lam * y) - 1 + lam * y := by
          simpa [neg_mul] using exp_neg_sub_one_add_nonneg (u := lam * y)
        have hlin_bd : Real.exp (-lam * y) - 1 + lam * y ≤ lam * y := by
          linarith [Real.exp_le_one_iff.mpr (show -lam * y ≤ 0 by nlinarith)]
        rw [show 1 - Real.exp (-lam * y) - lam * y = -(Real.exp (-lam * y) - 1 + lam * y) by ring,
          abs_neg, abs_of_nonneg hnn]
        nlinarith
      · rw [min_eq_left hy1, mul_one]
        have h01 : 0 ≤ 1 - Real.exp (-lam * y) ∧ 1 - Real.exp (-lam * y) ≤ 1 :=
          ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
            by linarith [Real.exp_pos (-lam * y)]⟩
        have habs : |1 - Real.exp (-lam * y) - lam| ≤ 1 + lam := by
          rw [abs_le]; constructor <;> linarith [h01.1, h01.2]
        nlinarith)
  rwa [integral_zero] at hlim

/-- Equality of branching and immigration mechanisms on $(0, \infty)$ uniquely determines all five
admissible CBI parameters. -/
theorem CBIParams.ext_of_mechanisms_eq {P₁ P₂ : CBIParams}
    (hR : ∀ lam > 0, P₁.branchingMechanism lam = P₂.branchingMechanism lam)
    (hF : ∀ lam > 0, P₁.immigrationMechanism lam = P₂.immigrationMechanism lam) :
    P₁ = P₂ := by
  have hR_nn : ∀ lam ≥ 0, P₁.branchingMechanism lam = P₂.branchingMechanism lam := fun lam hl ↦ by
    rcases eq_or_lt_of_le hl with rfl | hp
    · simp
    · exact hR lam hp
  have hF_nn : ∀ lam ≥ 0, P₁.immigrationMechanism lam = P₂.immigrationMechanism lam :=
    fun lam hl ↦ by
      rcases eq_or_lt_of_le hl with rfl | hp
      · simp
      · exact hF lam hp
  have hb_eq : P₁.immDrift = P₂.immDrift :=
    tendsto_nhds_unique (tendsto_div_immigrationMechanism_atTop P₁)
      ((tendsto_div_immigrationMechanism_atTop P₂).congr fun n ↦ by
        rw [hF ((n : ℝ) + 1) (by positivity)])
  have hc_eq : P₁.diffCoeff = P₂.diffCoeff :=
    neg_injective <| tendsto_nhds_unique (tendsto_div_sq_branchingMechanism_atTop P₁)
      ((tendsto_div_sq_branchingMechanism_atTop P₂).congr fun n ↦ by
        rw [hR ((n : ℝ) + 1) (by positivity)])
  have hm_eq : P₁.immMeasure = P₂.immMeasure := by
    have hI_eq : ∀ lam ≥ 0,
        ∫ y in Ioi 0, (1 - Real.exp (-lam * y)) ∂P₁.immMeasure =
          ∫ y in Ioi 0, (1 - Real.exp (-lam * y)) ∂P₂.immMeasure := fun lam hl ↦ by
      have h := hF_nn lam hl
      rw [CBIParams.immigrationMechanism_def, CBIParams.immigrationMechanism_def, hb_eq] at h
      linarith
    refine measure_eq_of_Iic_zero_of_weighted_laplace_eq P₁.immMeasure_Iic P₂.immMeasure_Iic
      (w := fun y ↦ 1 - Real.exp (-y)) (by fun_prop)
      (fun y hy ↦ sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)))
      (by simpa using P₁.integrableOn_one_sub_exp zero_le_one)
      (by simpa using P₂.integrableOn_one_sub_exp zero_le_one) fun n ↦ ?_
    have hstep : ∀ (P : CBIParams),
        ∫ y in Ioi 0, Real.exp (-(n : ℝ) * y) * (1 - Real.exp (-y)) ∂P.immMeasure =
          (∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 1) * y)) ∂P.immMeasure) -
            ∫ y in Ioi 0, (1 - Real.exp (-(n : ℝ) * y)) ∂P.immMeasure := fun P ↦ by
      rw [← integral_sub (P.integrableOn_one_sub_exp (by positivity))
        (P.integrableOn_one_sub_exp (Nat.cast_nonneg n))]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      have hexp : Real.exp (-((n : ℝ) + 1) * y) = Real.exp (-(n : ℝ) * y) * Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hstep P₁, hstep P₂, hI_eq ((n : ℝ) + 1) (by positivity), hI_eq n (Nat.cast_nonneg n)]
  have hμ_eq : P₁.branchMeasure = P₂.branchMeasure := by
    let J (P : CBIParams) (lam : ℝ) : ℝ := P.branchingMechanism lam + P.diffCoeff * lam ^ 2
    have hJ_eq : ∀ lam ≥ 0, J P₁ lam = J P₂ lam := fun lam hl ↦ by
      simp only [J, hR_nn lam hl, hc_eq]
    have hw_int : ∀ P : CBIParams,
        IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-y)) ^ 2) (Ioi 0) P.branchMeasure := fun P ↦ by
      refine P.integrableOn_branch_min.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hb := one_sub_exp_neg_mul_bounds zero_le_one hy0
      simp only [neg_one_mul, max_self, one_mul] at hb
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : (1 - Real.exp (-y)) ^ 2 ≤ (min 1 y) ^ 2 :=
        pow_le_pow_left₀ hb.1 hb.2 2
      refine hsq.trans ?_
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_right hy1, min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
      · rw [min_eq_left hy1, min_eq_left (by nlinarith : 1 ≤ y ^ 2)]; norm_num
    refine measure_eq_of_Iic_zero_of_weighted_laplace_eq P₁.branchMeasure_Iic P₂.branchMeasure_Iic
      (w := fun y ↦ (1 - Real.exp (-y)) ^ 2) (by fun_prop)
      (fun y hy ↦ sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))))
      (hw_int P₁) (hw_int P₂) fun n ↦ ?_
    have hstep : ∀ (P : CBIParams),
        ∫ y in Ioi 0, Real.exp (-(n : ℝ) * y) * (1 - Real.exp (-y)) ^ 2 ∂P.branchMeasure =
          2 * J P ((n : ℝ) + 1) - J P (n : ℝ) - J P ((n : ℝ) + 2) := fun P ↦ by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
      have hj : ∀ u, J P u = P.linDrift * u +
          ∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure := fun u ↦ by
        simp only [J, CBIParams.branchingMechanism_def]; ring
      rw [hj, hj, hj]
      have hlin_cancel :
          2 * (P.linDrift * ((n : ℝ) + 1) +
              ∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y)
                ∂P.branchMeasure) -
            (P.linDrift * (n : ℝ) +
              ∫ y in Ioi 0, (1 - Real.exp (-(n : ℝ) * y) - (n : ℝ) * min 1 y) ∂P.branchMeasure) -
            (P.linDrift * ((n : ℝ) + 2) +
              ∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 2) * y) - ((n : ℝ) + 2) * min 1 y)
                ∂P.branchMeasure) =
          (2 * ∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y)
              ∂P.branchMeasure) -
            (∫ y in Ioi 0, (1 - Real.exp (-(n : ℝ) * y) - (n : ℝ) * min 1 y) ∂P.branchMeasure) -
            ∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 2) * y) - ((n : ℝ) + 2) * min 1 y)
              ∂P.branchMeasure := by ring
      have hcomb :
          ∫ y in Ioi 0,
            ((2 * (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y) -
              (1 - Real.exp (-(n : ℝ) * y) - (n : ℝ) * min 1 y)) -
              (1 - Real.exp (-((n : ℝ) + 2) * y) - ((n : ℝ) + 2) * min 1 y))
            ∂P.branchMeasure =
          (2 * ∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y)
              ∂P.branchMeasure) -
            (∫ y in Ioi 0, (1 - Real.exp (-(n : ℝ) * y) - (n : ℝ) * min 1 y) ∂P.branchMeasure) -
            (∫ y in Ioi 0, (1 - Real.exp (-((n : ℝ) + 2) * y) - ((n : ℝ) + 2) * min 1 y)
              ∂P.branchMeasure) := by
        have hi1 := (P.integrableOn_branchingKernel hn1).const_mul 2
        have hi0 := P.integrableOn_branchingKernel hn0
        have hi2 := P.integrableOn_branchingKernel hn2
        have ha : IntegrableOn
            (fun y ↦ 2 * (1 - Real.exp (-((n : ℝ) + 1) * y) - ((n : ℝ) + 1) * min 1 y) -
              (1 - Real.exp (-(n : ℝ) * y) - (n : ℝ) * min 1 y))
            (Ioi 0) P.branchMeasure := hi1.sub hi0
        rw [integral_sub ha hi2, integral_sub hi1 hi0, integral_const_mul]
      rw [hlin_cancel, ← hcomb]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      have he1 : Real.exp (-((n : ℝ) + 1) * y) = Real.exp (-(n : ℝ) * y) * Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-((n : ℝ) + 2) * y) =
          Real.exp (-(n : ℝ) * y) * Real.exp (-y) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he1, he2]; ring
    rw [hstep P₁, hstep P₂, hJ_eq ((n : ℝ) + 1) (by positivity), hJ_eq n (Nat.cast_nonneg n),
      hJ_eq ((n : ℝ) + 2) (by positivity)]
  have hβ_eq : P₁.linDrift = P₂.linDrift := by
    have h1 := hR 1 zero_lt_one
    rw [CBIParams.branchingMechanism_def, CBIParams.branchingMechanism_def, hc_eq, hμ_eq] at h1
    linarith
  exact CBIParams.ext hc_eq hβ_eq hb_eq hm_eq hμ_eq

/-- Uniqueness of admissible CBI parameters from equality of `cbiGenerator` on `atsTestDomain` and
$[0, \infty)$. -/
theorem CBIParams.ext_of_cbiGenerator_eq {P₁ P₂ : CBIParams}
    (hgen : ∀ f ∈ atsTestDomain, ∀ x ≥ 0, cbiGenerator P₁ f x = cbiGenerator P₂ f x) :
    P₁ = P₂ := by
  refine CBIParams.ext_of_mechanisms_eq (fun lam hlam ↦ ?_) (fun lam hlam ↦ ?_)
  · have h0 := hgen (expNegTest lam) (expNegTest_mem_atsTestDomain hlam) 0 le_rfl
    have h1 := hgen (expNegTest lam) (expNegTest_mem_atsTestDomain hlam) 1 zero_le_one
    rw [cbiGenerator_expNegTest P₁ lam 0, cbiGenerator_expNegTest P₂ lam 0] at h0
    rw [cbiGenerator_expNegTest P₁ lam 1, cbiGenerator_expNegTest P₂ lam 1] at h1
    simp only [expNegTest_zero_right, mul_zero, zero_add, mul_one, neg_inj] at h0 h1
    have hexp_ne : expNegTest lam 1 ≠ 0 := (Real.exp_pos _).ne'
    have hsum : P₁.branchingMechanism lam + P₁.immigrationMechanism lam =
        P₂.branchingMechanism lam + P₂.immigrationMechanism lam :=
      neg_injective (mul_right_cancel₀ hexp_ne h1)
    linarith
  · have h0 := hgen (expNegTest lam) (expNegTest_mem_atsTestDomain hlam) 0 le_rfl
    rw [cbiGenerator_expNegTest P₁ lam 0, cbiGenerator_expNegTest P₂ lam 0] at h0
    simpa [expNegTest_zero_right] using h0

end ParameterUniqueness

/-! ### Concavity, local Lipschitz regularity, and linear lower bounds of CBI mechanisms -/

section MechanismRegularity

private lemma convexOn_exp_neg_mul {y : ℝ} :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun lam : ℝ ↦ Real.exp (-lam * y)) := by
  refine ⟨convex_Ici 0, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hc := convexOn_exp.2 (mem_univ (-u * y)) (mem_univ (-v * y)) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  exact (le_of_eq (congrArg Real.exp (by ring))).trans hc

namespace CBIParams

/-- Concavity of `P.immigrationMechanism` on $[0, \infty)$. -/
theorem concaveOn_immigrationMechanism (P : CBIParams) :
    ConcaveOn ℝ (Ici 0) P.immigrationMechanism := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have huv : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  simp only [immigrationMechanism_def, smul_eq_mul]
  have hlin : P.immDrift * (a * u + b * v) = a * (P.immDrift * u) + b * (P.immDrift * v) := by ring
  rw [hlin]
  have hint_a := (P.integrableOn_one_sub_exp hu).const_mul a
  have hint_b := (P.integrableOn_one_sub_exp hv).const_mul b
  have hcomb : a * (∫ y in Ioi 0, (1 - Real.exp (-u * y)) ∂P.immMeasure) +
      b * (∫ y in Ioi 0, (1 - Real.exp (-v * y)) ∂P.immMeasure) =
      ∫ y in Ioi 0, (a * (1 - Real.exp (-u * y)) + b * (1 - Real.exp (-v * y))) ∂P.immMeasure := by
    rw [← integral_const_mul a, ← integral_const_mul b, ← integral_add hint_a hint_b]
  have hinter : a * (P.immDrift * u + ∫ y in Ioi 0, (1 - Real.exp (-u * y)) ∂P.immMeasure) +
      b * (P.immDrift * v + ∫ y in Ioi 0, (1 - Real.exp (-v * y)) ∂P.immMeasure) =
      a * (P.immDrift * u) + b * (P.immDrift * v) +
        (a * (∫ y in Ioi 0, (1 - Real.exp (-u * y)) ∂P.immMeasure) +
          b * (∫ y in Ioi 0, (1 - Real.exp (-v * y)) ∂P.immMeasure)) := by ring
  rw [hinter, hcomb]
  refine add_le_add le_rfl (setIntegral_mono_on (hint_a.add hint_b)
    (P.integrableOn_one_sub_exp huv) measurableSet_Ioi fun y _ ↦ ?_)
  have hexp := (convexOn_exp_neg_mul (y := y)).2 hu hv ha hb hab
  simp only [smul_eq_mul] at hexp
  have _ : a + b = 1 := hab
  linarith

/-- Concavity of `P.branchingMechanism` on $[0, \infty)$. -/
theorem concaveOn_branchingMechanism (P : CBIParams) :
    ConcaveOn ℝ (Ici 0) P.branchingMechanism := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have huv : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  simp only [branchingMechanism_def, smul_eq_mul]
  have hquad : a * (-P.diffCoeff * u ^ 2 + P.linDrift * u) +
      b * (-P.diffCoeff * v ^ 2 + P.linDrift * v) ≤
      -P.diffCoeff * (a * u + b * v) ^ 2 + P.linDrift * (a * u + b * v) := by
    have hdiff : (-P.diffCoeff * (a * u + b * v) ^ 2 + P.linDrift * (a * u + b * v)) -
        (a * (-P.diffCoeff * u ^ 2 + P.linDrift * u) +
          b * (-P.diffCoeff * v ^ 2 + P.linDrift * v)) =
        P.diffCoeff * a * b * (u - v) ^ 2 := by
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      rw [hb_eq]; ring
    have hnn : 0 ≤ P.diffCoeff * a * b * (u - v) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg P.diffCoeff_nonneg ha) hb) (sq_nonneg _)
    linarith
  have hint_a := (P.integrableOn_branchingKernel hu).const_mul a
  have hint_b := (P.integrableOn_branchingKernel hv).const_mul b
  have hcomb : a * (∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure) +
      b * (∫ y in Ioi 0, (1 - Real.exp (-v * y) - v * min 1 y) ∂P.branchMeasure) =
      ∫ y in Ioi 0, (a * (1 - Real.exp (-u * y) - u * min 1 y) +
        b * (1 - Real.exp (-v * y) - v * min 1 y)) ∂P.branchMeasure := by
    rw [← integral_const_mul a, ← integral_const_mul b, ← integral_add hint_a hint_b]
  have hinter :
      a * (-P.diffCoeff * u ^ 2 + P.linDrift * u +
          ∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure) +
        b * (-P.diffCoeff * v ^ 2 + P.linDrift * v +
          ∫ y in Ioi 0, (1 - Real.exp (-v * y) - v * min 1 y) ∂P.branchMeasure) =
      (a * (-P.diffCoeff * u ^ 2 + P.linDrift * u) +
          b * (-P.diffCoeff * v ^ 2 + P.linDrift * v)) +
        (a * (∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure) +
          b * (∫ y in Ioi 0, (1 - Real.exp (-v * y) - v * min 1 y) ∂P.branchMeasure)) := by ring
  rw [hinter, hcomb]
  refine add_le_add hquad (setIntegral_mono_on (hint_a.add hint_b)
    (P.integrableOn_branchingKernel huv) measurableSet_Ioi fun y _ ↦ ?_)
  have hexp := (convexOn_exp_neg_mul (y := y)).2 hu hv ha hb hab
  simp only [smul_eq_mul] at hexp
  linarith

/-- If $\mathcal{F}_P(\lambda_0) > 0$ for some $\lambda_0 > 0$, then $\mathcal{F}_P(\lambda) > 0$
for every $\lambda > 0$. -/
theorem immigrationMechanism_pos_of_exists_pos (P : CBIParams)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hpos₀ : 0 < P.immigrationMechanism lam₀)
    {lam : ℝ} (hlam : 0 < lam) : 0 < P.immigrationMechanism lam := by
  rcases lt_or_ge lam lam₀ with hlt | hge
  · let θ : ℝ := lam / lam₀
    have hθ0 : 0 < θ := div_pos hlam hlam₀
    have hθ1 : θ ≤ 1 := (div_le_one hlam₀).mpr hlt.le
    have hconv := P.concaveOn_immigrationMechanism.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlam₀.le)
      (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, mul_zero, zero_add, immigrationMechanism_zero] at hconv
    have harg : θ * lam₀ = lam := div_mul_cancel₀ lam hlam₀.ne'
    rw [harg] at hconv
    exact (mul_pos hθ0 hpos₀).trans_le hconv
  · exact hpos₀.trans_le (P.immigrationMechanism_mono hlam₀.le hlam.le hge)

/-- Explicit spatial Lipschitz bound for `P.branchingMechanism` on every compact subinterval
$[a, b] \subset (0, \infty)$. -/
theorem lipschitzOn_branchingMechanism_Icc (P : CBIParams) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |P.branchingMechanism u - P.branchingMechanism v| ≤ L * |u - v| := by
  let M : ℝ := max b (a⁻¹ + 1)
  have hM_nn : 0 ≤ M := le_trans (ha.le.trans hab) (le_max_left _ _)
  let I_sq : ℝ := ∫ y in Ioi 0, min 1 (y ^ 2) ∂P.branchMeasure
  have hI_nn : 0 ≤ I_sq :=
    setIntegral_nonneg measurableSet_Ioi fun y _ ↦ le_min zero_le_one (sq_nonneg y)
  let L : ℝ := 2 * P.diffCoeff * b + |P.linDrift| + M * I_sq
  have hL_nn : 0 ≤ L := by
    have hb_nn : 0 ≤ b := ha.le.trans hab
    have h1 : 0 ≤ 2 * P.diffCoeff * b :=
      mul_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) hb_nn
    have h2 : 0 ≤ M * I_sq := mul_nonneg hM_nn hI_nn
    dsimp only [L]
    linarith [abs_nonneg P.linDrift]
  refine ⟨L, hL_nn, fun u hu v hv ↦ ?_⟩
  have hu0 : 0 ≤ u := ha.le.trans hu.1
  have hv0 : 0 ≤ v := ha.le.trans hv.1
  rw [branchingMechanism_def, branchingMechanism_def]
  have hquad : |(-P.diffCoeff * u ^ 2 + P.linDrift * u) - (-P.diffCoeff * v ^ 2 + P.linDrift * v)| ≤
      (2 * P.diffCoeff * b + |P.linDrift|) * |u - v| := by
    have hrew : (-P.diffCoeff * u ^ 2 + P.linDrift * u) - (-P.diffCoeff * v ^ 2 + P.linDrift * v) =
        (-P.diffCoeff * (u + v) + P.linDrift) * (u - v) := by ring
    rw [hrew, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hub : |u + v| ≤ 2 * b := by
      rw [abs_of_nonneg (add_nonneg hu0 hv0)]; linarith [hu.2, hv.2]
    calc
      |-P.diffCoeff * (u + v) + P.linDrift|
          ≤ |-P.diffCoeff * (u + v)| + |P.linDrift| := abs_add_le _ _
      _ = P.diffCoeff * |u + v| + |P.linDrift| := by
          rw [abs_mul, abs_neg, abs_of_nonneg P.diffCoeff_nonneg]
      _ ≤ 2 * P.diffCoeff * b + |P.linDrift| := by nlinarith [P.diffCoeff_nonneg]
  have hint_diff :
      |(∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure) -
        (∫ y in Ioi 0, (1 - Real.exp (-v * y) - v * min 1 y) ∂P.branchMeasure)| ≤
      M * I_sq * |u - v| := by
    rw [← integral_sub (P.integrableOn_branchingKernel hu0) (P.integrableOn_branchingKernel hv0),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_int : IntegrableOn (fun y : ℝ ↦ M * |u - v| * min 1 (y ^ 2))
        (Ioi 0) P.branchMeasure := P.integrableOn_branch_min.const_mul (M * |u - v|)
    have hmono : ∫ y in Ioi 0,
        ‖(1 - Real.exp (-u * y) - u * min 1 y) - (1 - Real.exp (-v * y) - v * min 1 y)‖
          ∂P.branchMeasure ≤
        ∫ y in Ioi 0, M * |u - v| * min 1 (y ^ 2) ∂P.branchMeasure := by
      refine setIntegral_mono_on
        (((P.integrableOn_branchingKernel hu0).sub (P.integrableOn_branchingKernel hv0)).norm)
        hdom_int measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      let φ : ℝ → ℝ := fun r ↦ 1 - Real.exp (-r * y) - r * min 1 y
      have hφ_deriv : ∀ r, HasDerivAt φ (y * Real.exp (-r * y) - min 1 y) r := fun r ↦ by
        have he : HasDerivAt (fun z : ℝ ↦ Real.exp (-z * y)) (-y * Real.exp (-r * y)) r := by
          have hlin : HasDerivAt (fun z : ℝ ↦ -z * y) (-y) r := by
            simpa using (hasDerivAt_id' r).neg.mul_const y
          exact hlin.exp.congr_deriv (by ring)
        have hl : HasDerivAt (fun z : ℝ ↦ z * min 1 y) (min 1 y) r :=
          ((hasDerivAt_id' r).mul_const (min 1 y)).congr_deriv (by ring)
        exact ((he.const_sub 1).sub hl).congr_deriv (by ring)
      have hφ_bd : ∀ r ∈ Icc a b, ‖deriv φ r‖ ≤ M * min 1 (y ^ 2) := fun r hr ↦ by
        rw [(hφ_deriv r).deriv, Real.norm_eq_abs]
        have hr0 : 0 ≤ r := ha.le.trans hr.1
        rcases le_total y 1 with hy1 | hy1
        · rw [min_eq_right hy1, min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
          have hsub_nn : 0 ≤ 1 - Real.exp (-r * y) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
          have hsub_le : 1 - Real.exp (-r * y) ≤ r * y := by
            linarith [Real.add_one_le_exp (-r * y)]
          rw [show y * Real.exp (-r * y) - y = -(y * (1 - Real.exp (-r * y))) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg hy0.le hsub_nn)]
          have hrb : r ≤ M := hr.2.trans (le_max_left _ _)
          nlinarith
        · rw [min_eq_left hy1, min_eq_left (by nlinarith : 1 ≤ y ^ 2), mul_one]
          have hay : y * Real.exp (-r * y) ≤ a⁻¹ := by
            have h1 : y * Real.exp (-r * y) ≤ y * Real.exp (-a * y) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hr.1])) hy0.le
            have h2 : a * y ≤ Real.exp (a * y) := by
              linarith [Real.add_one_le_exp (a * y)]
            have h3 : y * Real.exp (-a * y) ≤ a⁻¹ := by
              rw [show -a * y = -(a * y) by ring, Real.exp_neg, ← div_eq_mul_inv,
                div_le_iff₀ (Real.exp_pos _), le_inv_mul_iff₀ ha]
              linarith
            exact h1.trans h3
          have hnn : 0 ≤ y * Real.exp (-r * y) := mul_nonneg hy0.le (Real.exp_pos _).le
          have habs : |y * Real.exp (-r * y) - 1| ≤ a⁻¹ + 1 := by
            rw [abs_le]; constructor <;> linarith [inv_pos.mpr ha]
          exact habs.trans (le_max_right _ _)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a b)
        (fun r _ ↦ (hφ_deriv r).differentiableAt) hφ_bd (convex_Icc a b) hv hu
      dsimp only [φ] at hmvt
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      rw [Real.norm_eq_abs]
      exact hmvt.trans_eq (by ring)
    refine hmono.trans ?_
    rw [integral_const_mul]
    dsimp only [I_sq]; linarith
  calc
    |(-P.diffCoeff * u ^ 2 + P.linDrift * u +
        ∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure) -
      (-P.diffCoeff * v ^ 2 + P.linDrift * v +
        ∫ y in Ioi 0, (1 - Real.exp (-v * y) - v * min 1 y) ∂P.branchMeasure)|
        = |((-P.diffCoeff * u ^ 2 + P.linDrift * u) - (-P.diffCoeff * v ^ 2 + P.linDrift * v)) +
            ((∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure) -
              (∫ y in Ioi 0, (1 - Real.exp (-v * y) - v * min 1 y) ∂P.branchMeasure))| := by ring_nf
    _ ≤ |(-P.diffCoeff * u ^ 2 + P.linDrift * u) - (-P.diffCoeff * v ^ 2 + P.linDrift * v)| +
        |(∫ y in Ioi 0, (1 - Real.exp (-u * y) - u * min 1 y) ∂P.branchMeasure) -
          (∫ y in Ioi 0, (1 - Real.exp (-v * y) - v * min 1 y) ∂P.branchMeasure)| := abs_add_le _ _
    _ ≤ (2 * P.diffCoeff * b + |P.linDrift|) * |u - v| + M * I_sq * |u - v| :=
        add_le_add hquad hint_diff
    _ = L * |u - v| := by dsimp only [L]; ring

/-- Lower linear bound $\mathcal{R}_P(\lambda) \ge -K_u\,\lambda$ on $[0, u]$ ($u \ge 0$). -/
theorem branchingMechanism_ge_neg_linear_on_Icc (P : CBIParams) {u : ℝ} (hu : 0 ≤ u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ lam ∈ Icc 0 u, P.branchingMechanism lam ≥ -K * lam := by
  let I_sq : ℝ := ∫ y in Ioi 0, min 1 (y ^ 2) ∂P.branchMeasure
  have hI_nn : 0 ≤ I_sq :=
    setIntegral_nonneg measurableSet_Ioi fun y _ ↦ le_min zero_le_one (sq_nonneg y)
  let K : ℝ := P.diffCoeff * u + |P.linDrift| + (u / 2 + 1) * I_sq
  have hK_nn : 0 ≤ K := by
    have hc_nn : 0 ≤ P.diffCoeff := P.diffCoeff_nonneg
    dsimp only [K]; positivity
  refine ⟨K, hK_nn, fun lam ⟨hl0, hlu⟩ ↦ ?_⟩
  rw [branchingMechanism_def]
  have hquad : -P.diffCoeff * lam ^ 2 + P.linDrift * lam ≥
      -(P.diffCoeff * u + |P.linDrift|) * lam := by
    have h1 : P.diffCoeff * lam ^ 2 ≤ P.diffCoeff * u * lam :=
      (mul_le_mul_of_nonneg_left (by nlinarith : lam ^ 2 ≤ u * lam)
        P.diffCoeff_nonneg).trans_eq (by ring)
    have h2 : -|P.linDrift| * lam ≤ P.linDrift * lam :=
      mul_le_mul_of_nonneg_right (neg_abs_le P.linDrift) hl0
    linarith
  have hint_ge : ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂P.branchMeasure ≥
      -((u / 2 + 1) * I_sq) * lam := by
    have hdom : IntegrableOn (fun y : ℝ ↦ -((u / 2 + 1) * lam * min 1 (y ^ 2)))
        (Ioi 0) P.branchMeasure := (P.integrableOn_branch_min.const_mul ((u / 2 + 1) * lam)).neg
    have hmono : ∫ y in Ioi 0, -((u / 2 + 1) * lam * min 1 (y ^ 2)) ∂P.branchMeasure ≤
        ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂P.branchMeasure := by
      refine setIntegral_mono_on hdom (P.integrableOn_branchingKernel hl0) measurableSet_Ioi
        fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_right hy1, min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
        have hbd : Real.exp (-lam * y) - 1 + lam * y ≤ (lam * y) ^ 2 / 2 := by
          simpa [neg_mul] using exp_neg_sub_one_add_le_half_sq (mul_nonneg hl0 hy0.le)
        have hlu_sq : (lam * y) ^ 2 / 2 ≤ (u / 2 + 1) * lam * y ^ 2 := by
          have : lam * (lam * y ^ 2) ≤ u * (lam * y ^ 2) :=
            mul_le_mul_of_nonneg_right hlu (mul_nonneg hl0 (sq_nonneg y))
          nlinarith [sq_nonneg y]
        linarith
      · rw [min_eq_left hy1, min_eq_left (by nlinarith : 1 ≤ y ^ 2), mul_one, mul_one]
        have h1 : 0 ≤ 1 - Real.exp (-lam * y) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        nlinarith
    refine le_trans ?_ hmono
    rw [integral_neg, integral_const_mul]
    dsimp only [I_sq]; linarith
  dsimp only [K]; linarith

end CBIParams

end MechanismRegularity

end ProbabilityTheory
