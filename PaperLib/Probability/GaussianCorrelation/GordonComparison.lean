module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.GaussianCorrelation.Slepian
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Gordon's Monotone Functional Comparison and Exponential-Moment Slepian Inequalities

This module extends Slepian's orthant comparison inequality
(`PaperLib.Probability.GaussianCorrelation.Slepian`) to general function-space Gaussian processes
`Ω → I → ℝ` and develops first-order stochastic dominance of finite extrema, Gordon's (1985,
Corollary 1.3) comparison inequality for arbitrary nondecreasing observables $\psi$, Slepian's
linear expectation comparison for maxima and minima, and exponential-moment comparison inequalities
$\mathbb{E}_2[\exp(c \max_i Y_i)] \le \mathbb{E}_1[\exp(c \max_i X_i)]$ for $c \ge 0$ (including
linear forms of independent standard Gaussians), together with strict-separation and
hypothesis-sharpness witnesses.

All results are derived strictly under standard Lean axioms by transferring function-space Gaussian
laws to `EuclideanSpace ℝ I` via `WithLp.toLp 2` and combining Slepian's orthant inequalities with
first-order stochastic dominance calculus (`PaperLib.Probability.Coupling.MonotoneCoupling`).

## Main declarations

- **Function-space and second-moment Slepian orthant comparisons**:
  `ProbabilityTheory.slepian_measureReal_forall_le`,
  `ProbabilityTheory.slepian_measureReal_forall_le_of_integral_mul`,
  `ProbabilityTheory.slepian_measureReal_forall_ge`,
  `ProbabilityTheory.HasGaussianLaw.measureReal_forall_ge_of_cov_le`.
- **First-order stochastic dominance of extrema**:
  `ProbabilityTheory.slepian_measureReal_sup'_le`,
  `ProbabilityTheory.isStochasticallyDominated_map_sup'_of_slepian`,
  `ProbabilityTheory.isStochasticallyDominated_map_inf'_of_slepian`,
  `ProbabilityTheory.HasGaussianLaw.isStochasticallyDominated_map_sup'_of_cov_le`,
  `ProbabilityTheory.HasGaussianLaw.isStochasticallyDominated_map_inf'_of_cov_le`.
- **Gordon's monotone comparison for extrema (1985)**:
  `ProbabilityTheory.slepian_integral_sup'_comp_ge`,
  `ProbabilityTheory.slepian_integral_inf'_comp_le`,
  `ProbabilityTheory.slepian_integral_sup'_comp_ge_of_integral_mul`,
  `ProbabilityTheory.slepian_integral_inf'_comp_le_of_integral_mul`,
  `ProbabilityTheory.HasGaussianLaw.integral_sup'_comp_ge_of_cov_le`,
  `ProbabilityTheory.HasGaussianLaw.integral_inf'_comp_le_of_cov_le`.
- **Slepian's expectation and exponential-moment comparisons**:
  `ProbabilityTheory.slepian_integral_sup'_ge`,
  `ProbabilityTheory.slepian_integral_inf'_le`,
  `ProbabilityTheory.slepian_integral_sup'_ge_of_integral_mul`,
  `ProbabilityTheory.slepian_integral_inf'_le_of_integral_mul`,
  `ProbabilityTheory.slepian_integral_exp_mul_sup'_ge`,
  `ProbabilityTheory.HasGaussianLaw.integral_exp_mul_sup'_ge_of_cov_le`,
  `ProbabilityTheory.slepian_integral_exp_mul_sup'_ge_of_integral_mul`,
  `ProbabilityTheory.slepian_integral_exp_mul_sup'_linear_pi_gaussianReal`.
- **Strict-separation and hypothesis-sharpness witnesses**:
  `ProbabilityTheory.slepian_strict_fin_two_witness`,
  `ProbabilityTheory.slepian_not_without_diag_eq_witness`.

## References

* Mihailo Stojnic, *RDT based upper bounds on the largest average submatrix values*,
  arXiv:2609.18312 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Function-Space Transfer and Orthant Reductions -/

section OrthantTransfer

private lemma hasGaussianLaw_toLp {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {P : Measure Ω} {X : Ω → I → ℝ} (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (X ω)) P := by
  let _ : Fintype I := Fintype.ofFinite I
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ I :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : I ↦ ℝ).symm.toContinuousLinearMap
  have hL : Measurable L := L.continuous.measurable
  refine ⟨hL.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [show (fun ω ↦ WithLp.toLp 2 (X ω)) = L ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hX.aemeasurable]
  have := hX.isGaussian_map
  exact isGaussian_map_of_measurable (L := L) hL

private lemma hasGaussianLaw_ofLp {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ I} (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω i ↦ X ω i) P := by
  let _ : Fintype I := Fintype.ofFinite I
  let L : EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : I ↦ ℝ).toContinuousLinearMap
  have hL : Measurable L := L.continuous.measurable
  refine ⟨hL.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [show (fun ω i ↦ X ω i) = L ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hX.aemeasurable]
  have := hX.isGaussian_map
  exact isGaussian_map_of_measurable (L := L) hL

private lemma hasGaussianLaw_neg_coord {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {P : Measure Ω} {X : Ω → I → ℝ} (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω i ↦ -(X ω i)) P := by
  let _ : Countable I := Finite.to_countable
  let L : (I → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun v i := -(v i)
      map_add' _ _ := by ext; simp [add_comm]
      map_smul' _ _ := by ext; simp
      cont := continuous_pi fun i ↦ (continuous_apply i).neg }
  have hL : Measurable L := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  refine ⟨hL.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [show (fun ω i ↦ -(X ω i)) = L ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hX.aemeasurable]
  have := hX.isGaussian_map
  exact isGaussian_map_of_measurable (L := L) hL

private lemma cov_neg_coord {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → I → ℝ) (i j : I) :
    cov[fun ω ↦ -(Z ω i), fun ω ↦ -(Z ω j); P] = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] := by
  change cov[-(fun ω ↦ Z ω i), -(fun ω ↦ Z ω j); P] = _
  rw [covariance_neg_left, covariance_neg_right, neg_neg]

private lemma cov_eq_integral_mul_of_centered {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → I → ℝ} (hX : HasGaussianLaw X P)
    (hEX : ∀ i, ∫ ω, X ω i ∂P = 0) (i j : I) :
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = ∫ ω, X ω i * X ω j ∂P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [covariance_eq_sub (hX.eval i).memLp_two (hX.eval j).memLp_two]
  simp [hEX i, hEX j]

private lemma cov_eq_of_integral_mul {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, ∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂)
    (hoff : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂) :
    (∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂]) ∧
    (∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) :=
  ⟨fun i ↦ by
      rw [cov_eq_integral_mul_of_centered hX hEX, cov_eq_integral_mul_of_centered hY hEY]
      simpa only [sq] using hdiag i,
    fun i j hij ↦ by
      rw [cov_eq_integral_mul_of_centered hX hEX, cov_eq_integral_mul_of_centered hY hEY]
      exact hoff i j hij⟩

/-- **Slepian's normal comparison inequality (lower orthant, function-space form).** Let `X` and
`Y` be centered jointly Gaussian random vectors indexed by a finite set `I` (possibly with
singular covariance matrices) such that `Cov(X_i, X_i) = Cov(Y_i, Y_i)` for all `i` and
`Cov(X_i, X_j) ≤ Cov(Y_i, Y_j)` for all `i ≠ j`. Then for every threshold vector `t : I → ℝ`,
`P₁.real {ω | ∀ i, X ω i ≤ t i} ≤ P₂.real {ω | ∀ i, Y ω i ≤ t i}`. -/
theorem slepian_measureReal_forall_le {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Finite I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) (t : I → ℝ) :
    P₁.real {ω | ∀ i, X ω i ≤ t i} ≤ P₂.real {ω | ∀ i, Y ω i ≤ t i} := by
  have hvar (i : I) : Var[fun ω ↦ (WithLp.toLp 2 (X ω)) i; P₁] =
      Var[fun ω ↦ (WithLp.toLp 2 (Y ω)) i; P₂] := by
    rw [← covariance_self (hX.eval i).aemeasurable, ← covariance_self (hY.eval i).aemeasurable]
    exact hdiag i
  exact (hasGaussianLaw_toLp hX).measureReal_forall_le_of_cov_le (hasGaussianLaw_toLp hY)
    hEX hEY hvar hoff t

/-- **Slepian's normal comparison inequality (second-moment form).** Equivalent formulation of
`slepian_measureReal_forall_le` in terms of `∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂`
and `∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂` for `i ≠ j`. -/
theorem slepian_measureReal_forall_le_of_integral_mul {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Finite I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ}
    {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, ∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂)
    (hoff : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂) (t : I → ℝ) :
    P₁.real {ω | ∀ i, X ω i ≤ t i} ≤ P₂.real {ω | ∀ i, Y ω i ≤ t i} :=
  let h := cov_eq_of_integral_mul hX hY hEX hEY hdiag hoff
  slepian_measureReal_forall_le hX hY hEX hEY h.1 h.2 t

/-- **Slepian's normal comparison inequality (upper orthant).** Under the hypotheses of
`slepian_measureReal_forall_le`,
`P₁.real {ω | ∀ i, t i ≤ X ω i} ≤ P₂.real {ω | ∀ i, t i ≤ Y ω i}`. -/
theorem slepian_measureReal_forall_ge {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Finite I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) (t : I → ℝ) :
    P₁.real {ω | ∀ i, t i ≤ X ω i} ≤ P₂.real {ω | ∀ i, t i ≤ Y ω i} := by
  have hle := slepian_measureReal_forall_le (hasGaussianLaw_neg_coord hX)
    (hasGaussianLaw_neg_coord hY) (fun i ↦ by rw [integral_neg, hEX i, neg_zero])
    (fun i ↦ by rw [integral_neg, hEY i, neg_zero])
    (fun i ↦ by rw [cov_neg_coord P₁ X i i, cov_neg_coord P₂ Y i i]; exact hdiag i)
    (fun i j hij ↦ by rw [cov_neg_coord P₁ X i j, cov_neg_coord P₂ Y i j]; exact hoff i j hij)
    (fun i ↦ -t i)
  simpa only [neg_le_neg_iff] using hle

/-- **Random-vector Slepian's inequality (upper orthant, real-valued probability form)**: if
`X : Ω → EuclideanSpace ℝ ι` and `Y : Ω' → EuclideanSpace ℝ ι` have centered Gaussian laws with
matching coordinate variances and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` for all `i ≠ j`,
then `P.real {ω | ∀ i, t i ≤ X ω i} ≤ P'.real {ω' | ∀ i, t i ≤ Y ω' i}`. -/
theorem HasGaussianLaw.measureReal_forall_ge_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P'])
    (t : ι → ℝ) :
    P.real {ω | ∀ i, t i ≤ X ω i} ≤ P'.real {ω' | ∀ i, t i ≤ Y ω' i} := by
  refine slepian_measureReal_forall_ge (hasGaussianLaw_ofLp hX) (hasGaussianLaw_ofLp hY)
    hX_mean hY_mean (fun i ↦ ?_) hcov t
  rw [covariance_self ((hasGaussianLaw_ofLp hX).eval i).aemeasurable,
    covariance_self ((hasGaussianLaw_ofLp hY).eval i).aemeasurable]
  exact hvar i

end OrthantTransfer

/-! ### Stochastic Dominance and Gordon's Monotone Functional Comparison -/

section MonotoneCorollaries

/-- **Slepian's comparison for the CDF of the maximum.** Under Slepian's covariance ordering on a
nonempty finite index set `I`, `P₁.real {ω | sup' X ω ≤ u} ≤ P₂.real {ω | sup' Y ω ≤ u}` for
every `u : ℝ`. -/
theorem slepian_measureReal_sup'_le {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ}
    {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) (u : ℝ) :
    P₁.real {ω | Finset.univ.sup' Finset.univ_nonempty (X ω) ≤ u} ≤
      P₂.real {ω | Finset.univ.sup' Finset.univ_nonempty (Y ω) ≤ u} := by
  rw [show {ω | Finset.univ.sup' Finset.univ_nonempty (X ω) ≤ u} = {ω | ∀ i, X ω i ≤ u} by
      ext ω; simp [Finset.sup'_le_iff],
    show {ω | Finset.univ.sup' Finset.univ_nonempty (Y ω) ≤ u} = {ω | ∀ i, Y ω i ≤ u} by
      ext ω; simp [Finset.sup'_le_iff]]
  exact slepian_measureReal_forall_le hX hY hEX hEY hdiag hoff (fun _ ↦ u)

/-- **First-order stochastic dominance for the maximum.** Under Slepian's covariance ordering on a
nonempty finite index set `I`, `sup' Y` is stochastically dominated by `sup' X`. -/
theorem isStochasticallyDominated_map_sup'_of_slepian {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) :
    IsStochasticallyDominated
      (P₂.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (Y ω))
      (P₁.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (X ω)) := by
  have hP₁ := hX.isProbabilityMeasure
  have hP₂ := hY.isProbabilityMeasure
  let supFn : (I → ℝ) → ℝ := fun v ↦ Finset.univ.sup' Finset.univ_nonempty v
  have haeX : AEMeasurable (fun ω ↦ supFn (X ω)) P₁ :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_apply i).measurable.comp_aemeasurable hX.aemeasurable
  have haeY : AEMeasurable (fun ω ↦ supFn (Y ω)) P₂ :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_apply i).measurable.comp_aemeasurable hY.aemeasurable
  have : IsProbabilityMeasure (P₁.map (fun ω ↦ supFn (X ω))) := ⟨by
    rw [Measure.map_apply_of_aemeasurable haeX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P₂.map (fun ω ↦ supFn (Y ω))) := ⟨by
    rw [Measure.map_apply_of_aemeasurable haeY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (isStochasticallyDominated_iff_cdf_le _ _).mpr fun u ↦ ?_
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable haeX measurableSet_Iic,
    Measure.map_apply_of_aemeasurable haeY measurableSet_Iic, ← measureReal_def, ← measureReal_def]
  exact slepian_measureReal_sup'_le hX hY hEX hEY hdiag hoff u

/-- **First-order stochastic dominance for the maximum (`EuclideanSpace` form).** -/
theorem HasGaussianLaw.isStochasticallyDominated_map_sup'_of_cov_le {Ω₁ Ω₂ I : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → EuclideanSpace ℝ I} {Y : Ω₂ → EuclideanSpace ℝ I}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P₁] = Var[fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) :
    IsStochasticallyDominated
      (P₂.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ Y ω i)
      (P₁.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X ω i) :=
  isStochasticallyDominated_map_sup'_of_slepian (hasGaussianLaw_ofLp hX) (hasGaussianLaw_ofLp hY)
    hEX hEY (fun i ↦ by
      rw [covariance_self ((hasGaussianLaw_ofLp hX).eval i).aemeasurable,
        covariance_self ((hasGaussianLaw_ofLp hY).eval i).aemeasurable]
      exact hvar i) hoff

/-- **First-order stochastic dominance for the minimum.** Under Slepian's covariance ordering on a
nonempty finite index set `I`, `inf' X` is stochastically dominated by `inf' Y`. -/
theorem isStochasticallyDominated_map_inf'_of_slepian
    {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) :
    IsStochasticallyDominated
      (P₁.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (X ω))
      (P₂.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (Y ω)) := by
  have hXneg := hasGaussianLaw_neg_coord hX
  have hYneg := hasGaussianLaw_neg_coord hY
  have hdom_neg := isStochasticallyDominated_map_sup'_of_slepian hXneg hYneg
    (fun i ↦ by rw [integral_neg, hEX i, neg_zero]) (fun i ↦ by rw [integral_neg, hEY i, neg_zero])
    (fun i ↦ by rw [cov_neg_coord P₁ X i i, cov_neg_coord P₂ Y i i]; exact hdiag i)
    (fun i j hij ↦ by rw [cov_neg_coord P₁ X i j, cov_neg_coord P₂ Y i j]; exact hoff i j hij)
  have hP₁ := hX.isProbabilityMeasure
  have hP₂ := hY.isProbabilityMeasure
  let supFn : (I → ℝ) → ℝ := fun v ↦ Finset.univ.sup' Finset.univ_nonempty v
  let infFn : (I → ℝ) → ℝ := fun v ↦ Finset.univ.inf' Finset.univ_nonempty v
  have hsup_meas : Measurable supFn :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).measurable
  have haeX_sup : AEMeasurable (fun ω ↦ supFn fun i ↦ -(X ω i)) P₁ :=
    hsup_meas.comp_aemeasurable hXneg.aemeasurable
  have haeY_sup : AEMeasurable (fun ω ↦ supFn fun i ↦ -(Y ω i)) P₂ :=
    hsup_meas.comp_aemeasurable hYneg.aemeasurable
  have : IsProbabilityMeasure (P₁.map fun ω ↦ supFn fun i ↦ -(X ω i)) := ⟨by
    rw [Measure.map_apply_of_aemeasurable haeX_sup MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hinf_eq_neg (v : I → ℝ) : infFn v = -supFn (fun i ↦ -v i) :=
    le_antisymm (le_neg.mpr (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        le_neg.mpr (by rw [neg_neg]; exact Finset.inf'_le v (Finset.mem_univ i))))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
        neg_le.mpr (Finset.le_sup' (fun j ↦ -v j) (Finset.mem_univ i)))
  have hmap_X_eq : (P₁.map fun ω ↦ infFn (X ω)) =
      (P₁.map fun ω ↦ supFn fun i ↦ -(X ω i)).map Neg.neg := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable haeX_sup]
    congr 1; ext ω; exact hinf_eq_neg (X ω)
  have hmap_Y_eq : (P₂.map fun ω ↦ infFn (Y ω)) =
      (P₂.map fun ω ↦ supFn fun i ↦ -(Y ω i)).map Neg.neg := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable haeY_sup]
    congr 1; ext ω; exact hinf_eq_neg (Y ω)
  change IsStochasticallyDominated (P₁.map fun ω ↦ infFn (X ω)) (P₂.map fun ω ↦ infFn (Y ω))
  rw [hmap_X_eq, hmap_Y_eq]
  refine (isStochasticallyDominated_iff_lowerSet).mpr ⟨by simp, fun L hL_meas hL_low ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hL_meas, Measure.map_apply measurable_neg hL_meas]
  exact hdom_neg.measure_upperSet_le (measurable_neg hL_meas)
    fun _ _ hab ha ↦ hL_low (neg_le_neg hab) ha

/-- **First-order stochastic dominance for the minimum (`EuclideanSpace` form).** -/
theorem HasGaussianLaw.isStochasticallyDominated_map_inf'_of_cov_le {Ω₁ Ω₂ I : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → EuclideanSpace ℝ I} {Y : Ω₂ → EuclideanSpace ℝ I}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P₁] = Var[fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) :
    IsStochasticallyDominated
      (P₁.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X ω i)
      (P₂.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ Y ω i) :=
  isStochasticallyDominated_map_inf'_of_slepian (hasGaussianLaw_ofLp hX) (hasGaussianLaw_ofLp hY)
    hEX hEY (fun i ↦ by
      rw [covariance_self ((hasGaussianLaw_ofLp hX).eval i).aemeasurable,
        covariance_self ((hasGaussianLaw_ofLp hY).eval i).aemeasurable]
      exact hvar i) hoff

private lemma integral_monotone_comp_le_of_dom {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ}
    (hdom : IsStochasticallyDominated (P₁.map f₁) (P₂.map f₂))
    (hf₁ : AEMeasurable f₁ P₁) (hf₂ : AEMeasurable f₂ P₂) [IsProbabilityMeasure P₁]
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψ₁ : Integrable (fun ω ↦ ψ (f₁ ω)) P₁) (hψ₂ : Integrable (fun ω ↦ ψ (f₂ ω)) P₂) :
    ∫ ω, ψ (f₁ ω) ∂P₁ ≤ ∫ ω, ψ (f₂ ω) ∂P₂ := by
  have : IsFiniteMeasure (P₁.map f₁) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hf₁ MeasurableSet.univ, Set.preimage_univ]; simp⟩
  have hle := hdom.integral_le_of_monotone hψ hψ.measurable
    ((integrable_map_measure hψ.measurable.aestronglyMeasurable hf₁).mpr hψ₁)
    ((integrable_map_measure hψ.measurable.aestronglyMeasurable hf₂).mpr hψ₂)
  rwa [integral_map hf₁ hψ.measurable.aestronglyMeasurable,
    integral_map hf₂ hψ.measurable.aestronglyMeasurable] at hle

/-- **Gordon's monotone comparison for maxima (Gordon, 1985, Corollary 1.3).** Under Slepian's
covariance ordering on a nonempty finite index set `I`, for every monotone function `ψ : ℝ → ℝ` such
that `sup' (ψ ∘ X)` and `sup' (ψ ∘ Y)` are integrable,
`∫ ω, sup' (ψ ∘ Y ω) ∂P₂ ≤ ∫ ω, sup' (ψ ∘ X ω) ∂P₁`. -/
theorem slepian_integral_sup'_comp_ge
    {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψX : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (X ω i)) P₁)
    (hψY : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) P₂) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) ∂P₂ ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (X ω i)) ∂P₁ := by
  have hP₂ := hY.isProbabilityMeasure
  have hsup_meas : Measurable (fun v : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty v) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).measurable
  have hcomp (v : I → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (v i)) =
        ψ (Finset.univ.sup' Finset.univ_nonempty v) :=
    (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty ψ fun a b ↦ hψ.map_sup a b).symm
  simp_rw [hcomp]
  exact integral_monotone_comp_le_of_dom
    (isStochasticallyDominated_map_sup'_of_slepian hX hY hEX hEY hdiag hoff)
    (hsup_meas.comp_aemeasurable hY.aemeasurable) (hsup_meas.comp_aemeasurable hX.aemeasurable)
    hψ (hψY.congr (ae_of_all _ fun ω ↦ hcomp (Y ω))) (hψX.congr (ae_of_all _ fun ω ↦ hcomp (X ω)))

/-- **Gordon's monotone comparison for maxima (`EuclideanSpace` form).** -/
theorem HasGaussianLaw.integral_sup'_comp_ge_of_cov_le
    {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → EuclideanSpace ℝ I} {Y : Ω₂ → EuclideanSpace ℝ I}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P₁] = Var[fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψX : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (X ω i)) P₁)
    (hψY : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) P₂) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) ∂P₂ ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (X ω i)) ∂P₁ :=
  slepian_integral_sup'_comp_ge (hasGaussianLaw_ofLp hX) (hasGaussianLaw_ofLp hY) hEX hEY
    (fun i ↦ by
      rw [covariance_self ((hasGaussianLaw_ofLp hX).eval i).aemeasurable,
        covariance_self ((hasGaussianLaw_ofLp hY).eval i).aemeasurable]
      exact hvar i) hoff hψ hψX hψY

/-- **Gordon's monotone comparison for minima (Gordon, 1985, Corollary 1.3).** Under Slepian's
covariance ordering on a nonempty finite index set `I`, for every monotone function `ψ : ℝ → ℝ` such
that `inf' (ψ ∘ X)` and `inf' (ψ ∘ Y)` are integrable,
`∫ ω, inf' (ψ ∘ X ω) ∂P₁ ≤ ∫ ω, inf' (ψ ∘ Y ω) ∂P₂`. -/
theorem slepian_integral_inf'_comp_le
    {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψX : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (X ω i)) P₁)
    (hψY : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) P₂) :
    ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (X ω i)) ∂P₁ ≤
      ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) ∂P₂ := by
  have hP₁ := hX.isProbabilityMeasure
  have hinf_meas : Measurable (fun v : I → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty v) :=
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).measurable
  have hcomp (v : I → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (v i)) =
        ψ (Finset.univ.inf' Finset.univ_nonempty v) :=
    (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty ψ fun a b ↦ hψ.map_inf a b).symm
  simp_rw [hcomp]
  exact integral_monotone_comp_le_of_dom
    (isStochasticallyDominated_map_inf'_of_slepian hX hY hEX hEY hdiag hoff)
    (hinf_meas.comp_aemeasurable hX.aemeasurable) (hinf_meas.comp_aemeasurable hY.aemeasurable)
    hψ (hψX.congr (ae_of_all _ fun ω ↦ hcomp (X ω))) (hψY.congr (ae_of_all _ fun ω ↦ hcomp (Y ω)))

/-- **Gordon's monotone comparison for minima (`EuclideanSpace` form).** -/
theorem HasGaussianLaw.integral_inf'_comp_le_of_cov_le
    {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → EuclideanSpace ℝ I} {Y : Ω₂ → EuclideanSpace ℝ I}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P₁] = Var[fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψX : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (X ω i)) P₁)
    (hψY : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) P₂) :
    ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (X ω i)) ∂P₁ ≤
      ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) ∂P₂ :=
  slepian_integral_inf'_comp_le (hasGaussianLaw_ofLp hX) (hasGaussianLaw_ofLp hY) hEX hEY
    (fun i ↦ by
      rw [covariance_self ((hasGaussianLaw_ofLp hX).eval i).aemeasurable,
        covariance_self ((hasGaussianLaw_ofLp hY).eval i).aemeasurable]
      exact hvar i) hoff hψ hψX hψY

/-- **Gordon's monotone comparison for maxima (second-moment form).** -/
theorem slepian_integral_sup'_comp_ge_of_integral_mul {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, ∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂)
    (hoff : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψX : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (X ω i)) P₁)
    (hψY : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) P₂) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) ∂P₂ ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (X ω i)) ∂P₁ :=
  let h := cov_eq_of_integral_mul hX hY hEX hEY hdiag hoff
  slepian_integral_sup'_comp_ge hX hY hEX hEY h.1 h.2 hψ hψX hψY

/-- **Gordon's monotone comparison for minima (second-moment form).** -/
theorem slepian_integral_inf'_comp_le_of_integral_mul {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, ∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂)
    (hoff : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hψX : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (X ω i)) P₁)
    (hψY : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) P₂) :
    ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (X ω i)) ∂P₁ ≤
      ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (Y ω i)) ∂P₂ :=
  let h := cov_eq_of_integral_mul hX hY hEX hEY hdiag hoff
  slepian_integral_inf'_comp_le hX hY hEX hEY h.1 h.2 hψ hψX hψY

end MonotoneCorollaries

/-! ### Linear Expectation and Exponential-Moment Comparisons -/

section ExpectationAndExponential

private lemma integrable_sup'_inf'_of_hasGaussianLaw {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    [Nonempty I] {P : Measure Ω} {X : Ω → I → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (X ω)) P ∧
    Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (X ω)) P := by
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦ (hX.eval i).integrable.norm).mono'
      ((Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).measurable
        |>.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_),
    (integrable_finsetSum Finset.univ fun i _ ↦ (hX.eval i).integrable.norm).mono'
      ((Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).measurable
        |>.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X ω)
    rw [Real.norm_eq_abs, hi₀]
    exact Finset.single_le_sum (f := fun i ↦ ‖X ω i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (X ω)
    rw [Real.norm_eq_abs, hi₀]
    exact Finset.single_le_sum (f := fun i ↦ ‖X ω i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀)

private lemma integrable_exp_mul_sup'_of_hasGaussianLaw {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] {P : Measure Ω} {X : Ω → I → ℝ} (hX : HasGaussianLaw X P) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * Finset.univ.sup' Finset.univ_nonempty (X ω))) P := by
  have hP := hX.isProbabilityMeasure
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_map_measure (Real.continuous_exp.comp
      (continuous_const_mul c)).aestronglyMeasurable (hX.eval i).aemeasurable).mp
      (by rw [(hX.eval i).map_eq_gaussianReal]; exact integrable_exp_mul_gaussianReal c)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul (Continuous.finset_sup'_apply
      Finset.univ_nonempty fun i _ ↦ continuous_apply i))).measurable.comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X ω); rw [hi₀]
  exact Finset.single_le_sum (f := fun i ↦ Real.exp (c * X ω i))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)

private lemma hasGaussianLaw_linear_pi {I ι : Type*} [Finite I] [Fintype ι] (A : I → ι → ℝ) :
    HasGaussianLaw (fun g : ι → ℝ ↦ fun i : I ↦ ∑ a : ι, A i a * g a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord (a : ι) : HasGaussianLaw (fun g : ι → ℝ ↦ g a) μ₀ := by
    refine ⟨(measurable_pi_apply a).aemeasurable, ?_⟩
    change IsGaussian (μ₀.map (Function.eval a))
    rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).map_eq]
    infer_instance
  let L : (ι → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun g i := ∑ a : ι, A i a * g a
      map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]
      cont := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun a _ ↦
        continuous_const.mul (continuous_apply a) }
  exact ((iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ))
    (fun _ ↦ aemeasurable_id)).hasGaussianLaw hcoord).map_of_measurable L L.continuous.measurable

private lemma integral_linear_pi {I ι : Type*} [Fintype ι] (A : I → ι → ℝ) (i : I) :
    ∫ g : ι → ℝ, (∑ a : ι, A i a * g a) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hint (a : ι) : Integrable (fun g : ι → ℝ ↦ A i a * g a) μ₀ :=
    ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp_of_integrable
      ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).const_mul (A i a)
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint a]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hev : (∫ g : ι → ℝ, g a ∂μ₀) = ∫ x : ℝ, x ∂gaussianReal 0 1 := by
    have him := integral_map (μ := μ₀) (φ := Function.eval a) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply a).aemeasurable continuous_id.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).map_eq] at him
    exact him.symm
  rw [integral_const_mul, hev, integral_id_gaussianReal, mul_zero]

private lemma cov_linear_pi {I ι : Type*} [Fintype ι] (A : I → ι → ℝ) (i j : I) :
    cov[fun g : ι → ℝ ↦ ∑ a : ι, A i a * g a, fun g : ι → ℝ ↦ ∑ a : ι, A j a * g a;
      Measure.pi fun _ : ι ↦ gaussianReal 0 1] = ∑ a : ι, A i a * A j a := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmem0 (a : ι) : MemLp (fun g : ι → ℝ ↦ g a) 2 μ₀ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a)
  have hcov0 (a b : ι) : cov[fun g : ι → ℝ ↦ g a, fun g : ι → ℝ ↦ g b; μ₀] =
      if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, covariance_self (hmem0 a).aemeasurable]
      have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a
      have hv : Var[id; μ₀.map (Function.eval a)] = Var[fun g : ι → ℝ ↦ g a; μ₀] :=
        variance_map aemeasurable_id hmp.measurable.aemeasurable
      rw [← hv, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hab, ↓reduceIte]
      exact ((iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ))
        (fun _ ↦ aemeasurable_id)).indepFun hab).covariance_eq_zero (hmem0 a) (hmem0 b)
  rw [covariance_fun_sum_left (fun a ↦ (hmem0 a).const_mul (A i a))
    (memLp_finsetSum _ fun b _ ↦ (hmem0 b).const_mul (A j b))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [covariance_fun_sum_right (fun b ↦ (hmem0 b).const_mul (A j b)) ((hmem0 a).const_mul (A i a))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov0 a]
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba])
    (fun hm ↦ absurd (Finset.mem_univ a) hm)]
  simp only [↓reduceIte]; ring

/-- **Slepian's expectation comparison for maxima.** Under Slepian's covariance ordering on a
nonempty finite index set `I`, `∫ ω, sup' (Y ω) ∂P₂ ≤ ∫ ω, sup' (X ω) ∂P₁`. -/
theorem slepian_integral_sup'_ge {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ}
    {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (Y ω) ∂P₂ ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (X ω) ∂P₁ :=
  slepian_integral_sup'_comp_ge hX hY hEX hEY hdiag hoff monotone_id
    (integrable_sup'_inf'_of_hasGaussianLaw hX).1 (integrable_sup'_inf'_of_hasGaussianLaw hY).1

/-- **Slepian's expectation comparison for minima.** Under Slepian's covariance ordering on a
nonempty finite index set `I`, `∫ ω, inf' (X ω) ∂P₁ ≤ ∫ ω, inf' (Y ω) ∂P₂`. -/
theorem slepian_integral_inf'_le {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → I → ℝ}
    {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) :
    ∫ ω, Finset.univ.inf' Finset.univ_nonempty (X ω) ∂P₁ ≤
      ∫ ω, Finset.univ.inf' Finset.univ_nonempty (Y ω) ∂P₂ :=
  slepian_integral_inf'_comp_le hX hY hEX hEY hdiag hoff monotone_id
    (integrable_sup'_inf'_of_hasGaussianLaw hX).2 (integrable_sup'_inf'_of_hasGaussianLaw hY).2

/-- **Slepian's expectation comparison for maxima (second-moment form).** -/
theorem slepian_integral_sup'_ge_of_integral_mul {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, ∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂)
    (hoff : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (Y ω) ∂P₂ ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (X ω) ∂P₁ :=
  slepian_integral_sup'_comp_ge_of_integral_mul hX hY hEX hEY hdiag hoff monotone_id
    (integrable_sup'_inf'_of_hasGaussianLaw hX).1 (integrable_sup'_inf'_of_hasGaussianLaw hY).1

/-- **Slepian's expectation comparison for minima (second-moment form).** -/
theorem slepian_integral_inf'_le_of_integral_mul {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, ∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂)
    (hoff : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂) :
    ∫ ω, Finset.univ.inf' Finset.univ_nonempty (X ω) ∂P₁ ≤
      ∫ ω, Finset.univ.inf' Finset.univ_nonempty (Y ω) ∂P₂ :=
  slepian_integral_inf'_comp_le_of_integral_mul hX hY hEX hEY hdiag hoff monotone_id
    (integrable_sup'_inf'_of_hasGaussianLaw hX).2 (integrable_sup'_inf'_of_hasGaussianLaw hY).2

/-- **Slepian's exponential-moment comparison for maxima.** For every `c ≥ 0`, under Slepian's
covariance ordering on a nonempty finite index set `I`,
`∫ ω, exp (c * sup' (Y ω)) ∂P₂ ≤ ∫ ω, exp (c * sup' (X ω)) ∂P₁`. -/
theorem slepian_integral_exp_mul_sup'_ge {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty (Y ω)) ∂P₂ ≤
      ∫ ω, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty (X ω)) ∂P₁ := by
  have hmono : Monotone fun x : ℝ ↦ Real.exp (c * x) := fun _ _ hxy ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hc)
  have hcomp_eq (v : I → ℝ) : Real.exp (c * Finset.univ.sup' Finset.univ_nonempty v) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.exp (c * v i) :=
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun x : ℝ ↦ Real.exp (c * x))
      fun a b ↦ hmono.map_sup a b
  simp_rw [hcomp_eq]
  exact slepian_integral_sup'_comp_ge hX hY hEX hEY hdiag hoff hmono
    ((integrable_exp_mul_sup'_of_hasGaussianLaw hX c).congr (ae_of_all _ fun ω ↦ hcomp_eq (X ω)))
    ((integrable_exp_mul_sup'_of_hasGaussianLaw hY c).congr (ae_of_all _ fun ω ↦ hcomp_eq (Y ω)))

/-- **Slepian's exponential-moment comparison for maxima (`EuclideanSpace` form).** -/
theorem HasGaussianLaw.integral_exp_mul_sup'_ge_of_cov_le {Ω₁ Ω₂ I : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [Nonempty I]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → EuclideanSpace ℝ I} {Y : Ω₂ → EuclideanSpace ℝ I}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P₁] = Var[fun ω ↦ Y ω i; P₂])
    (hoff : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P₁] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₂]) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ Y ω i) ∂P₂ ≤
      ∫ ω, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ X ω i) ∂P₁ :=
  slepian_integral_exp_mul_sup'_ge (hasGaussianLaw_ofLp hX) (hasGaussianLaw_ofLp hY) hEX hEY
    (fun i ↦ by
      rw [covariance_self ((hasGaussianLaw_ofLp hX).eval i).aemeasurable,
        covariance_self ((hasGaussianLaw_ofLp hY).eval i).aemeasurable]
      exact hvar i) hoff hc

/-- **Slepian's exponential-moment comparison for maxima (second-moment form).** -/
theorem slepian_integral_exp_mul_sup'_ge_of_integral_mul {Ω₁ Ω₂ I : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype I] [Nonempty I] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → I → ℝ} {Y : Ω₂ → I → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hdiag : ∀ i, ∫ ω, (X ω i) ^ 2 ∂P₁ = ∫ ω, (Y ω i) ^ 2 ∂P₂)
    (hoff : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P₁ ≤ ∫ ω, Y ω i * Y ω j ∂P₂) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty (Y ω)) ∂P₂ ≤
      ∫ ω, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty (X ω)) ∂P₁ :=
  let h := cov_eq_of_integral_mul hX hY hEX hEY hdiag hoff
  slepian_integral_exp_mul_sup'_ge hX hY hEX hEY h.1 h.2 hc

/-- **Slepian's exponential-moment comparison for linear Gaussian forms.** If `A : I → ι₁ → ℝ`
and `B : I → ι₂ → ℝ` satisfy `∑ a, (A i a) ^ 2 = ∑ b, (B i b) ^ 2` for all `i` and
`∑ a, A i a * A j a ≤ ∑ b, B i b * B j b` for all `i ≠ j`, then for all `0 ≤ c`,
`∫ h, exp (c * sup'_i ∑ b, B i b * h b) ≤ ∫ g, exp (c * sup'_i ∑ a, A i a * g a)`. -/
theorem slepian_integral_exp_mul_sup'_linear_pi_gaussianReal
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i : I, ∑ a : ι₁, (A i a) ^ 2 = ∑ b : ι₂, (B i b) ^ 2)
    (hoff : ∀ i j : I, i ≠ j → ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ h, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  refine slepian_integral_exp_mul_sup'_ge (hasGaussianLaw_linear_pi A) (hasGaussianLaw_linear_pi B)
    (integral_linear_pi A) (integral_linear_pi B) (fun i ↦ ?_) (fun i j hij ↦ ?_) hc
  · rw [cov_linear_pi A i i, cov_linear_pi B i i]
    simpa only [sq] using hdiag i
  · rw [cov_linear_pi A i j, cov_linear_pi B i j]
    exact hoff i j hij

end ExpectationAndExponential

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma hasGaussianLaw_const_fin2_gaussianReal :
    HasGaussianLaw (fun (z : ℝ) (_ : Fin 2) ↦ z) (gaussianReal 0 1) := by
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    { toFun z _ := z, map_add' _ _ := rfl, map_smul' _ _ := rfl
      cont := continuous_pi fun _ ↦ continuous_id }
  exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map_of_measurable L
    L.continuous.measurable

/-- **Nontrivial strict separation witness for Slepian's inequality on `Fin 2`.** For two
independent standard Gaussians `X = (g 0, g 1)` and identical standard Gaussians `Y = (z, z)`,
the Slepian hypotheses hold strictly off-diagonal (`0 < 1`) with equal unit variances, and both
the orthant inequality (`1 / 4 < 1 / 2`) and the supremum expectation inequality
(`0 < E[max(g 0, g 1)]`) are strict. -/
theorem slepian_strict_fin_two_witness :
    let μ₁ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let μ₂ : Measure ℝ := gaussianReal 0 1
    let X : (Fin 2 → ℝ) → Fin 2 → ℝ := fun g i ↦ g i
    let Y : ℝ → Fin 2 → ℝ := fun z _ ↦ z
    HasGaussianLaw X μ₁ ∧ HasGaussianLaw Y μ₂ ∧
    (∀ i, ∫ g, X g i ∂μ₁ = 0) ∧ (∀ i, ∫ z, Y z i ∂μ₂ = 0) ∧
    (∀ i, cov[fun g ↦ X g i, fun g ↦ X g i; μ₁] = cov[fun z ↦ Y z i, fun z ↦ Y z i; μ₂]) ∧
    (∀ i j, i ≠ j → cov[fun g ↦ X g i, fun g ↦ X g j; μ₁] <
      cov[fun z ↦ Y z i, fun z ↦ Y z j; μ₂]) ∧
    μ₁.real {g | ∀ i, X g i ≤ 0} < μ₂.real {z | ∀ i, Y z i ≤ 0} ∧
    ∫ z, Finset.univ.sup' Finset.univ_nonempty (Y z) ∂μ₂ <
      ∫ g, Finset.univ.sup' Finset.univ_nonempty (X g) ∂μ₁ := by
  classical
  let μ₁ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let μ₂ : Measure ℝ := gaussianReal 0 1
  let X : (Fin 2 → ℝ) → Fin 2 → ℝ := fun g i ↦ g i
  let Y : ℝ → Fin 2 → ℝ := fun z _ ↦ z
  let IdM : Fin 2 → Fin 2 → ℝ := fun i a ↦ if i = a then 1 else 0
  have hX_eq : X = fun g i ↦ ∑ a : Fin 2, IdM i a * g a := by ext g i; simp [X, IdM]
  have hX : HasGaussianLaw X μ₁ := hX_eq ▸ hasGaussianLaw_linear_pi IdM
  have hEX (i : Fin 2) : ∫ g, X g i ∂μ₁ = 0 := by rw [hX_eq]; exact integral_linear_pi IdM i
  have hcovX (i j : Fin 2) : cov[fun g ↦ X g i, fun g ↦ X g j; μ₁] = if i = j then 1 else 0 := by
    have hX_coord (k : Fin 2) : (fun g : Fin 2 → ℝ ↦ X g k) =
        fun g ↦ ∑ a : Fin 2, IdM k a * g a := by ext g; exact congrFun (congrFun hX_eq g) k
    rw [show cov[fun g ↦ X g i, fun g ↦ X g j; μ₁] = ∑ a : Fin 2, IdM i a * IdM j a by
      simpa only [hX_coord] using cov_linear_pi IdM i j]
    by_cases hij : i = j
    · subst hij; simp [IdM]
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun a _ ↦ by
        by_cases hia : i = a <;> by_cases hja : j = a <;> simp_all [IdM]
  have hcovY (i j : Fin 2) : cov[fun z ↦ Y z i, fun z ↦ Y z j; μ₂] = 1 := by
    change cov[id, id; μ₂] = 1
    rw [covariance_self aemeasurable_id, variance_id_gaussianReal, NNReal.coe_one]
  have hhalf : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hP₁ : μ₁.real {g | ∀ i, X g i ≤ 0} = 1 / 4 := by
    rw [measureReal_def, show {g : Fin 2 → ℝ | ∀ i, X g i ≤ 0} =
      Set.univ.pi (fun _ : Fin 2 ↦ Iic (0 : ℝ)) by
      ext g; simp only [X, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic], Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    rw [← measureReal_def, hhalf]; norm_num
  have hintY : ∫ z, Finset.univ.sup' Finset.univ_nonempty (Y z) ∂μ₂ = 0 := by
    simp_rw [show ∀ z : ℝ, Finset.univ.sup' Finset.univ_nonempty (Y z) = z from fun z ↦ le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (Y z) (Finset.mem_univ 0))]
    exact integral_id_gaussianReal
  have hintX_pos : 0 < ∫ g, Finset.univ.sup' Finset.univ_nonempty (X g) ∂μ₁ := by
    have hsupX (g : Fin 2 → ℝ) :
        Finset.univ.sup' Finset.univ_nonempty (X g) = (g 0 + g 1 + |g 0 - g 1|) / 2 := by
      rw [show Finset.univ.sup' Finset.univ_nonempty (X g) = max (g 0) (g 1) from le_antisymm
        (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
          fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
        (max_le (Finset.le_sup' (X g) (Finset.mem_univ 0))
          (Finset.le_sup' (X g) (Finset.mem_univ 1)))]
      rcases le_total (g 0) (g 1) with hle | hle
      · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    have habs_int : Integrable (fun g : Fin 2 → ℝ ↦ |g 0 - g 1|) μ₁ :=
      ((hX.eval 0).integrable.sub (hX.eval 1).integrable).abs
    have hsum_int : Integrable (fun g : Fin 2 → ℝ ↦ g 0 + g 1) μ₁ :=
      (hX.eval 0).integrable.add (hX.eval 1).integrable
    rw [show ∫ g, Finset.univ.sup' Finset.univ_nonempty (X g) ∂μ₁ = (∫ g, |g 0 - g 1| ∂μ₁) / 2 by
      simp_rw [hsupX]
      rw [integral_div, integral_add hsum_int habs_int,
        integral_add (hX.eval 0).integrable (hX.eval 1).integrable,
        hEX 0, hEX 1, add_zero, zero_add]]
    let B : Set (Fin 2 → ℝ) := {g : Fin 2 → ℝ | g 0 ∈ Set.Icc 1 2 ∧ g 1 ∈ Set.Icc (-1) 0}
    have hbox_pos : 0 < μ₁ B := by
      rw [show B = Set.univ.pi (Fin.cons (Set.Icc (1 : ℝ) 2)
          (Fin.cons (Set.Icc (-1 : ℝ) 0) finZeroElim)) by
        ext g; simp only [B, mem_ofPred_eq, mem_univ_pi]
        exact ⟨fun hg i ↦ by fin_cases i <;> [exact hg.1; exact hg.2], fun hg ↦ ⟨hg 0, hg 1⟩⟩,
        Measure.pi_pi]
      simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one]
      have hpos (a b : ℝ) (hab : a < b) : (0 : ℝ≥0∞) < gaussianReal 0 1 (Set.Icc a b) :=
        lt_of_lt_of_le (TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
          (l := (a : EReal)) (r := (b : EReal)) (by exact_mod_cast hab))
          (measure_mono fun x hx ↦ by
            simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hx
            exact ⟨hx.1.le, hx.2.le⟩)
      exact ENNReal.mul_pos (hpos 1 2 (by norm_num)).ne' (hpos (-1) 0 (by norm_num)).ne'
    have hlow : μ₁.real B ≤ ∫ g, |g 0 - g 1| ∂μ₁ := calc
      μ₁.real B = ∫ _g in B, (1 : ℝ) ∂μ₁ := by simp [smul_eq_mul]
      _ ≤ ∫ g in B, |g 0 - g 1| ∂μ₁ := setIntegral_mono_on
            (integrableOn_const (measure_ne_top _ _)) habs_int.integrableOn
            ((measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
              (measurableSet_Icc.preimage (measurable_pi_apply 1)))
            fun g hg ↦ (by linarith [hg.1.1, hg.2.2] : 1 ≤ g 0 - g 1).trans (le_abs_self _)
      _ ≤ ∫ g, |g 0 - g 1| ∂μ₁ := setIntegral_le_integral habs_int (.of_forall fun _ ↦ abs_nonneg _)
    exact div_pos
      (lt_of_lt_of_le (ENNReal.toReal_pos hbox_pos.ne' (measure_ne_top _ _)) hlow) two_pos
  refine ⟨hX, hasGaussianLaw_const_fin2_gaussianReal, hEX, fun _ ↦ integral_id_gaussianReal,
    fun i ↦ by rw [hcovX i i, hcovY i i]; simp,
    fun i j hij ↦ by rw [hcovX i j, hcovY i j]; simp [hij],
    by rw [hP₁, show {z : ℝ | ∀ i : Fin 2, Y z i ≤ 0} = Iic (0 : ℝ) by ext z; simp [Y], hhalf]
       norm_num,
    by rw [hintY]; exact hintX_pos⟩

/-- **Equal-variance sharpness witness for Slepian's inequality.** Taking `X = (0, 0)` and
`Y = (Z, Z)` with `Z ~ N(0, 1)` on `Fin 2`, both vectors are centered Gaussian and satisfy
`Cov(X_i, X_j) = 0 ≤ 1 = Cov(Y_i, Y_j)` for ALL `(i, j)` (including `i = j`), yet at `t = 0`
the lower-orthant inequality reverses strictly: `1 / 2 < 1`. Thus the equal-variance hypothesis
cannot be omitted. -/
theorem slepian_not_without_diag_eq_witness :
    let μ₁ : Measure Unit := Measure.dirac ()
    let μ₂ : Measure ℝ := gaussianReal 0 1
    let X : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let Y : ℝ → Fin 2 → ℝ := fun z _ ↦ z
    HasGaussianLaw X μ₁ ∧ HasGaussianLaw Y μ₂ ∧
    (∀ i, ∫ ω, X ω i ∂μ₁ = 0) ∧ (∀ i, ∫ z, Y z i ∂μ₂ = 0) ∧
    (∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ₁] ≤ cov[fun z ↦ Y z i, fun z ↦ Y z j; μ₂]) ∧
    μ₂.real {z | ∀ i, Y z i ≤ 0} < μ₁.real {ω | ∀ i, X ω i ≤ 0} := by
  let μ₁ : Measure Unit := Measure.dirac ()
  let μ₂ : Measure ℝ := gaussianReal 0 1
  let X : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
  let Y : ℝ → Fin 2 → ℝ := fun z _ ↦ z
  have hX : HasGaussianLaw X μ₁ := ⟨measurable_const.aemeasurable, by
    rw [show μ₁.map X = Measure.dirac (0 : Fin 2 → ℝ) by
      rw [Measure.map_const, measure_univ, one_smul]; rfl]
    infer_instance⟩
  have hcov (i j : Fin 2) : cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ₁] ≤
      cov[fun z ↦ Y z i, fun z ↦ Y z j; μ₂] := by
    have h0 : cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ₁] = 0 := by simp [X, covariance]
    have h1 : cov[fun z ↦ Y z i, fun z ↦ Y z j; μ₂] = 1 := by
      change cov[id, id; μ₂] = 1
      rw [covariance_self aemeasurable_id, variance_id_gaussianReal, NNReal.coe_one]
    rw [h0, h1]; norm_num
  refine ⟨hX, hasGaussianLaw_const_fin2_gaussianReal, fun _ ↦ by simp only [integral_zero],
    fun _ ↦ integral_id_gaussianReal, hcov, by
      rw [show {ω : Unit | ∀ i : Fin 2, X ω i ≤ 0} = Set.univ by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i; simp [X],
        show {z : ℝ | ∀ i : Fin 2, Y z i ≤ 0} = Iic (0 : ℝ) by ext z; simp [Y],
        ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]; norm_num⟩

end Witnesses

end ProbabilityTheory
