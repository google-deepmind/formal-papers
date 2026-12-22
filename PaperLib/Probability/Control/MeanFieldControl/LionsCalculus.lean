module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lions Differential Calculus on 2-Wasserstein Space

This module develops Lions' differential calculus (L-derivatives) on the 2-Wasserstein space
`TauCeti.WassersteinSpace 2 E` via lifting functionals to `MeasureTheory.Lp E 2 P`, together
with the Lions regularity classes $C^1$, $C^2$, $C^{1,1}$, $C^{2,2}$, $C^{2,2}_{\mathrm{b,loc}}$,
$C^{1,2}$, $C^{1,2}_{\mathrm{b}}$, and $C^{1,2}_{\mathrm{b,loc}}$, and the mixed
partial-derivative commutativity lemmas ($\partial_x \partial_\mu = \partial_\mu \partial_x$ and
$\partial_t \partial_\mu = \partial_\mu \partial_t$). Lions Hessian symmetry lives in
`PaperLib.Probability.Control.MeanFieldControl.LionsHessian`, and concrete linear and quadratic
integral functional regularity theorems and witnesses live in
`PaperLib.Probability.Control.MeanFieldControl.IntegralFunctional`.

## Main declarations

- `PaperLib.ProbabilityTheory.wassersteinLaw`, `PaperLib.ProbabilityTheory.wassersteinLawOfLp`,
  `PaperLib.ProbabilityTheory.lipschitzWith_wassersteinLawOfLp`,
  `PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp`,
  `PaperLib.ProbabilityTheory.wassersteinLift`,
  `PaperLib.ProbabilityTheory.wassersteinDirac`,
  `PaperLib.ProbabilityTheory.wassersteinIntegral`,
  `PaperLib.ProbabilityTheory.lipschitzWith_wassersteinIntegral`:
  the `L²`-to-`P₂` law map, `L²` lift, Dirac measure, and linear expectation functional.
- `PaperLib.ProbabilityTheory.HasLionsDerivOnSpace`, `PaperLib.ProbabilityTheory.IsLionsC1On`,
  `PaperLib.ProbabilityTheory.IsLionsC2On`, `PaperLib.ProbabilityTheory.IsLionsMixedC11On`,
  `PaperLib.ProbabilityTheory.IsLionsMixedC22On`,
  `PaperLib.ProbabilityTheory.IsLionsMixedC22LocOn`,
  `PaperLib.ProbabilityTheory.IsLionsTimeC12On`,
  `PaperLib.ProbabilityTheory.IsLionsTimeC12BddOn`,
  `PaperLib.ProbabilityTheory.IsLionsTimeC12LocOn`,
  `PaperLib.ProbabilityTheory.IsLionsTimeC12BddOn.toLoc`:
  Lions L-derivative predicate (with algebraic and directional-derivative rules) and first- and
  second-order, mixed spatial-measure, and time-measure regularity classes.
- `PaperLib.ProbabilityTheory.lions_commute_x_mu_ae`,
  `PaperLib.ProbabilityTheory.lions_commute_x_mu_ae_dim1`,
  `PaperLib.ProbabilityTheory.lions_commute_t_mu_ae`,
  `PaperLib.ProbabilityTheory.lions_commute_t_mu_ae_dim1`:
  mixed spatial/measure and time/measure commutativity lemmas and their 1D specializations.

## References

- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I:
  Mean Field FBSDEs, Control, and Games*, Probability Theory and Stochastic Modelling 83,
  Springer, 2018 (doi:10.1007/978-3-319-58920-6).
- P. Cardaliaguet, F. Delarue, J.-M. Lasry, and P.-L. Lions, *The Master Equation and the
  Convergence Problem in Mean Field Games*, Annals of Mathematics Studies 201, Princeton
  University Press, 2019 (doi:10.23943/princeton/9780691190716.001.0001).
- R. Buckdahn, J. Li, S. Peng, and C. Rainer, "Mean-field stochastic differential equations and
  associated PDEs," *The Annals of Probability* 45(2):824–878, 2017 (doi:10.1214/15-aop1076).
- J.-F. Chassagneux, D. Crisan, and F. Delarue, *A Probabilistic Approach to Classical Solutions of
  the Master Equation for Large Population Equilibria*, Memoirs of the AMS 1379, 2022
  (doi:10.1090/memo/1379).
- W. Gangbo and A. Tudorascu, "On differentiability in the Wasserstein space and well-posedness
  for Hamilton–Jacobi equations," *Journal de Mathématiques Pures et Appliquées* 125:119–174,
  2019 (doi:10.1016/j.matpur.2018.09.003).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Law map, `L²` lift, Dirac measure, and linear expectation functional -/

section WassersteinLaw

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]

/-- The law of a square-integrable random variable `X` under `P` as a point of the
2-Wasserstein space `TauCeti.WassersteinSpace 2 E`. -/
@[expose] def wassersteinLaw [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : MemLp X 2 P) : TauCeti.WassersteinSpace 2 E :=
  TauCeti.WassersteinSpace.mk
    (⟨P.map X, (Measure.isProbabilityMeasure_map_iff hX.aestronglyMeasurable.aemeasurable).2
      inferInstance⟩ : ProbabilityMeasure E)
    (by
      rw [ProbabilityMeasure.coe_mk,
        TauCeti.hasFiniteMoment_map_iff_memLp_edist hX.aestronglyMeasurable.aemeasurable 0]
      exact (memLp_congr_eNorm hX.aestronglyMeasurable
        (measurable_edist_left.comp_aemeasurable
          hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hX)

theorem wassersteinLaw_def [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : MemLp X 2 P) :
    ((wassersteinLaw P X hX : ProbabilityMeasure E) : Measure E) = P.map X :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

@[simp, grind =]
theorem wassersteinLaw_toMeasure [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : MemLp X 2 P) :
    ((wassersteinLaw P X hX : ProbabilityMeasure E) : Measure E) = P.map X :=
  wassersteinLaw_def P X hX

/-- Almost-everywhere equal square-integrable random variables have the same 2-Wasserstein law. -/
theorem wassersteinLaw_congr_ae [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : X =ᵐ[P] Y) :
    wassersteinLaw P X hX = wassersteinLaw P Y hY :=
  TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    simpa [wassersteinLaw_toMeasure] using Measure.map_congr hXY

/-- The law map from `Lp E 2 P` into `TauCeti.WassersteinSpace 2 E`. -/
@[expose] def wassersteinLawOfLp [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Lp E 2 P) : TauCeti.WassersteinSpace 2 E :=
  wassersteinLaw P θ (Lp.memLp θ)

theorem wassersteinLawOfLp_def [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Lp E 2 P) : wassersteinLawOfLp P θ = wassersteinLaw P θ (Lp.memLp θ) := rfl

@[simp, grind =]
theorem wassersteinLawOfLp_toMeasure [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Lp E 2 P) : ((wassersteinLawOfLp P θ : ProbabilityMeasure E) : Measure E) = P.map θ := by
  simp [wassersteinLawOfLp]

@[simp, grind =]
theorem wassersteinLawOfLp_toLp [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → E} (hX : MemLp X 2 P) :
    wassersteinLawOfLp P (hX.toLp X) = wassersteinLaw P X hX :=
  wassersteinLaw_congr_ae (Lp.memLp _) hX hX.coeFn_toLp

/-- The law map `Lp E 2 P → TauCeti.WassersteinSpace 2 E` is `1`-Lipschitz. -/
theorem lipschitzWith_wassersteinLawOfLp [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] :
    LipschitzWith 1 (wassersteinLawOfLp (E := E) P) := by
  intro θ₁ θ₂
  simp only [ENNReal.coe_one, one_mul, TauCeti.WassersteinSpace.edist_def,
    wassersteinLawOfLp_toMeasure]
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) P.isCoupling_diagonalCoupling
    (Lp.aestronglyMeasurable θ₁) (Lp.aestronglyMeasurable θ₂)).trans_eq ?_
  have hmeas : AEStronglyMeasurable (fun q : Ω × Ω ↦ edist (θ₁ q.1) (θ₂ q.2)) P.diagonalCoupling :=
    continuous_edist.comp_aestronglyMeasurable₂
      ((Lp.aestronglyMeasurable θ₁).comp_quasiMeasurePreserving
        P.isCoupling_diagonalCoupling.measurePreserving_fst.quasiMeasurePreserving)
      ((Lp.aestronglyMeasurable θ₂).comp_quasiMeasurePreserving
        P.isCoupling_diagonalCoupling.measurePreserving_snd.quasiMeasurePreserving)
  rw [← eLpNorm_comp_measurePreserving hmeas P.measurePreserving_diagonal]
  change eLpNorm (fun ω ↦ edist (θ₁ ω) (θ₂ ω)) 2 P = edist θ₁ θ₂
  rw [eDist_eq_eNorm_sub, MeasureTheory.Lp.eNorm_def]
  refine eLpNorm_congr_eNorm_ae (continuous_edist.comp_aestronglyMeasurable₂
    (Lp.aestronglyMeasurable θ₁) (Lp.aestronglyMeasurable θ₂)) (Lp.aestronglyMeasurable (θ₁ - θ₂))
    ((Lp.coeFn_sub θ₁ θ₂).mono fun ω hω ↦ ?_)
  rw [eNorm_eq_self, eDist_eq_eNorm_sub, hω, Pi.sub_apply]

/-- The law map `Lp E 2 P → TauCeti.WassersteinSpace 2 E` is continuous. -/
theorem continuous_wassersteinLawOfLp [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] :
    Continuous (wassersteinLawOfLp (E := E) P) :=
  (lipschitzWith_wassersteinLawOfLp P).continuous

/-- The Lions `L²` lift of a functional `f : TauCeti.WassersteinSpace 2 E → ℝ` to `Lp E 2 P`. -/
@[expose] def wassersteinLift [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (θ : Lp E 2 P) : ℝ :=
  f (wassersteinLawOfLp P θ)

theorem wassersteinLift_def [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (θ : Lp E 2 P) :
    wassersteinLift P f θ = f (wassersteinLawOfLp P θ) := rfl

@[simp, grind =]
theorem wassersteinLift_apply [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (θ : Lp E 2 P) :
    wassersteinLift P f θ = f (wassersteinLawOfLp P θ) := rfl

/-- The Dirac mass at `x : E` as a point of `TauCeti.WassersteinSpace 2 E`. -/
@[expose] def wassersteinDirac [BorelSpace E] (x : E) : TauCeti.WassersteinSpace 2 E :=
  TauCeti.WassersteinSpace.mk (diracProba x) (by
    rw [TauCeti.hasFiniteMoment_def]
    refine ⟨x, MeasureTheory.MemLp.of_eNorm_bound measurable_edist_right.aestronglyMeasurable
      ENNReal.zero_ne_top ?_⟩
    change ∀ᵐ y ∂Measure.dirac x, ‖edist x y‖ₑ ≤ 0
    simp only [eNorm_eq_self]
    rw [ae_dirac_iff (measurableSet_le measurable_edist_right measurable_const)]; simp)

theorem wassersteinDirac_def [BorelSpace E] (x : E) :
    ((wassersteinDirac x : ProbabilityMeasure E) : Measure E) = Measure.dirac x := by
  rw [wassersteinDirac, TauCeti.WassersteinSpace.coe_mk]; rfl

@[simp, grind =]
theorem wassersteinDirac_toMeasure [BorelSpace E] (x : E) :
    ((wassersteinDirac x : ProbabilityMeasure E) : Measure E) = Measure.dirac x :=
  wassersteinDirac_def x

@[simp]
theorem wassersteinLaw_dirac [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (x : E) :
    wassersteinLaw P (fun _ ↦ x) (memLp_const x) = wassersteinDirac x :=
  TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    simp [Measure.map_const]

/-- Integration of a scalar function `φ : E → ℝ` against a 2-Wasserstein probability measure. -/
@[expose] def wassersteinIntegral (μ : TauCeti.WassersteinSpace 2 E) (φ : E → ℝ) : ℝ :=
  ∫ x, φ x ∂((μ : ProbabilityMeasure E) : Measure E)

theorem wassersteinIntegral_def (μ : TauCeti.WassersteinSpace 2 E) (φ : E → ℝ) :
    wassersteinIntegral μ φ = ∫ x, φ x ∂((μ : ProbabilityMeasure E) : Measure E) := rfl

@[simp, grind =]
theorem wassersteinIntegral_apply (μ : TauCeti.WassersteinSpace 2 E) (φ : E → ℝ) :
    wassersteinIntegral μ φ = ∫ x, φ x ∂((μ : ProbabilityMeasure E) : Measure E) := rfl

/-- Change-of-variables formula integrating `φ` against `wassersteinLaw P X hX`. -/
theorem wassersteinIntegral_wassersteinLaw [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → E} (hX : MemLp X 2 P) {φ : E → ℝ} (hφ : AEStronglyMeasurable φ (P.map X)) :
    wassersteinIntegral (wassersteinLaw P X hX) φ = ∫ ω, φ (X ω) ∂P := by
  rw [wassersteinIntegral_apply, wassersteinLaw_toMeasure]
  exact integral_map hX.aestronglyMeasurable.aemeasurable hφ

/-- Change-of-variables formula integrating `φ` against `wassersteinLawOfLp P θ`. -/
theorem wassersteinIntegral_wassersteinLawOfLp [BorelSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : Lp E 2 P) {φ : E → ℝ} (hφ : AEStronglyMeasurable φ (P.map θ)) :
    wassersteinIntegral (wassersteinLawOfLp P θ) φ = ∫ ω, φ (θ ω) ∂P :=
  wassersteinIntegral_wassersteinLaw P (Lp.memLp θ) hφ

/-- Integrating `φ` against the 2-Wasserstein Dirac measure `wassersteinDirac x` evaluates `φ x`. -/
@[grind =]
theorem wassersteinIntegral_dirac [BorelSpace E] (x : E) (φ : E → ℝ) :
    wassersteinIntegral (wassersteinDirac x) φ = φ x := by
  rw [wassersteinIntegral_apply, wassersteinDirac_toMeasure, integral_dirac]

/-- Every probability measure in `TauCeti.WassersteinSpace 2 E` has square-integrable norm. -/
theorem memLp_norm_of_wassersteinSpace [BorelSpace E] (ρ : TauCeti.WassersteinSpace 2 E) :
    MemLp (fun x : E ↦ ‖x‖) 2 ((ρ : ProbabilityMeasure E) : Measure E) := by
  have ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 ρ.hasFiniteMoment
  have hdist_x0 : MemLp (fun x : E ↦ ‖x - x₀‖) 2 ((ρ : ProbabilityMeasure E) : Measure E) :=
    (memLp_congr_eNorm
      (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      measurable_edist_right.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub, norm_sub_rev])).2 hx₀
  refine (MemLp.add (memLp_const ‖x₀‖) hdist_x0).mono' continuous_norm.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_le_insert' x x₀

/-- A `K`-Lipschitz function `φ : E → ℝ` induces a `K`-Lipschitz linear expectation functional
on `TauCeti.WassersteinSpace 2 E`. -/
theorem lipschitzWith_wassersteinIntegral [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ) :
    LipschitzWith K (fun μ : TauCeti.WassersteinSpace 2 E ↦ wassersteinIntegral μ φ) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [Real.dist_eq]
  have hcont : Continuous φ := hφ.continuous
  have hint_law : ∀ ρ : TauCeti.WassersteinSpace 2 E,
      Integrable φ ((ρ : ProbabilityMeasure E) : Measure E) := fun ρ ↦ by
    have h1 := ((memLp_norm_of_wassersteinSpace ρ).mono_exponent one_le_two).integrable le_rfl
    refine (Integrable.add (integrable_const |φ 0|) (h1.const_mul (K : ℝ))).mono'
      hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hsub := hφ.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at hsub
    change |φ x| ≤ |φ 0| + (K : ℝ) * ‖x‖
    linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0)]
  have hle_of_lt : ∀ c : ℝ≥0∞, TauCeti.wassersteinEDist 2
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) < c →
      c ≠ ∞ → |wassersteinIntegral μ φ - wassersteinIntegral ν φ| ≤ (K : ℝ) * c.toReal := by
    intro c hc hc_top
    obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hc
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hf1 : Integrable (fun z : E × E ↦ φ z.1) π :=
      hπ.measurePreserving_fst.integrable_comp_of_integrable (hint_law μ)
    have hf2 : Integrable (fun z : E × E ↦ φ z.2) π :=
      hπ.measurePreserving_snd.integrable_comp_of_integrable (hint_law ν)
    have hdiff : wassersteinIntegral μ φ - wassersteinIntegral ν φ = ∫ z, (φ z.1 - φ z.2) ∂π := by
      rw [integral_sub hf1 hf2, wassersteinIntegral_apply, wassersteinIntegral_apply,
        hπ.integral_comp_fst hcont.aestronglyMeasurable,
        hπ.integral_comp_snd hcont.aestronglyMeasurable]
    rw [hdiff]
    have hmeas_norm : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖) π :=
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hEq := eLpNorm_congr_eNorm_ae (p := 2) hmeas_norm measurable_edist.aestronglyMeasurable
      (.of_forall fun z : E × E ↦ by simp [eDist_eq_eNorm_sub])
    have hdist_lp2 : MemLp (fun z : E × E ↦ ‖z.1 - z.2‖) 2 π := by
      rw [memLp_iff_eLpNorm_of_isFiniteMeasure, hEq]; exact lt_of_lt_of_le hπlt le_top
    have hdist_int := (hdist_lp2.mono_exponent one_le_two).integrable le_rfl
    have habs : |∫ z, (φ z.1 - φ z.2) ∂π| ≤ (K : ℝ) * ∫ z, ‖z.1 - z.2‖ ∂π :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono (hf1.sub hf2).abs (hdist_int.const_mul (K : ℝ)) fun z ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul z.1 z.2).trans_eq
        (integral_const_mul _ _)
    refine habs.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    have h12 : eLpNorm (fun z : E × E ↦ ‖z.1 - z.2‖) 1 π ≤
        eLpNorm (fun z : E × E ↦ ‖z.1 - z.2‖) 2 π := by
      simpa [measure_univ] using eLpNorm_le_eLpNorm_of_exponent_le
        (f := fun z : E × E ↦ ‖z.1 - z.2‖) (μ := π) one_le_two
    have hnorm1 : ∫ z, ‖z.1 - z.2‖ ∂π = (eLpNorm (fun z : E × E ↦ ‖z.1 - z.2‖) 1 π).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hdist_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      · exact (integral_congr_ae (.of_forall fun z ↦ Real.norm_of_nonneg (norm_nonneg _))).symm
      · exact hmeas_norm
    rw [hnorm1]; rw [hEq] at h12
    exact ENNReal.toReal_mono hc_top (h12.trans hπlt.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  by_cases hK : (K : ℝ) = 0
  · have h0 := hle_of_lt _ (ENNReal.lt_add_right hne one_ne_zero)
      (ENNReal.add_ne_top.2 ⟨hne, ENNReal.one_ne_top⟩)
    simp only [hK, zero_mul] at h0 ⊢; linarith
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
    set δ := ε / (K : ℝ)
    have hδpos : 0 < δ := div_pos hε hKpos
    have h := hle_of_lt _ (ENNReal.lt_add_right hne (ENNReal.ofReal_pos.2 hδpos).ne')
      (ENNReal.add_ne_top.2 ⟨hne, ENNReal.ofReal_ne_top (r := δ)⟩)
    rw [ENNReal.toReal_add hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδpos.le,
      ← TauCeti.WassersteinSpace.dist_def] at h
    exact h.trans_eq (by rw [mul_add, mul_div_cancel₀ _ hK])

end WassersteinLaw

/-! ### Lions L-derivative and `C¹` class -/

section LionsDeriv

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `HasLionsDerivOnSpace P f df` states that the `L²` lift `θ ↦ f (law θ)` on `Lp E 2 P` is
Fréchet differentiable at every `θ : Lp E 2 P` with Riesz representative `ω ↦ df (law θ) (θ ω)`
in `Lp E 2 P`. -/
@[expose] def HasLionsDerivOnSpace (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (df : TauCeti.WassersteinSpace 2 E → E → E) : Prop :=
  ∀ θ : Lp E 2 P, ∃ hmem : MemLp (fun ω ↦ df (wassersteinLawOfLp P θ) (θ ω)) 2 P,
    HasFDerivAt (wassersteinLift P f) (innerSL ℝ (hmem.toLp _)) θ

theorem hasLionsDerivOnSpace_def (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (df : TauCeti.WassersteinSpace 2 E → E → E) :
    HasLionsDerivOnSpace P f df = ∀ θ : Lp E 2 P,
      ∃ hmem : MemLp (fun ω ↦ df (wassersteinLawOfLp P θ) (θ ω)) 2 P,
        HasFDerivAt (wassersteinLift P f) (innerSL ℝ (hmem.toLp _)) θ := rfl

@[grind =]
theorem hasLionsDerivOnSpace_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (df : TauCeti.WassersteinSpace 2 E → E → E) :
    HasLionsDerivOnSpace P f df ↔ ∀ θ : Lp E 2 P,
      ∃ hmem : MemLp (fun ω ↦ df (wassersteinLawOfLp P θ) (θ ω)) 2 P,
        HasFDerivAt (wassersteinLift P f) (innerSL ℝ (hmem.toLp _)) θ := Iff.rfl

/-- Directional derivative along a line `ε ↦ θ + ε • η` in `Lp E 2 P` at arbitrary `t : ℝ`. -/
theorem HasLionsDerivOnSpace.hasDerivAt_add_smul {P : Measure Ω} [IsProbabilityMeasure P]
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : HasLionsDerivOnSpace P f df) (θ η : Lp E 2 P) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ wassersteinLift P f (θ + ε • η))
      (∫ ω, ⟪df (wassersteinLawOfLp P (θ + t • η)) ((θ + t • η) ω), η ω⟫ ∂P) t := by
  obtain ⟨hmem, hfd⟩ := hf (θ + t • η)
  have hline : HasDerivAt (fun ε : ℝ ↦ θ + ε • η) η t := by
    simpa using ((hasDerivAt_id t).smul_const η).const_add θ
  have hcomp : HasDerivAt (fun ε : ℝ ↦ wassersteinLift P f (θ + ε • η))
      (innerSL ℝ (hmem.toLp _) η) t := by
    simpa [Function.comp_def] using hfd.comp_hasDerivAt t hline
  have heq : innerSL ℝ (hmem.toLp _) η =
      ∫ ω, ⟪df (wassersteinLawOfLp P (θ + t • η)) ((θ + t • η) ω), η ω⟫ ∂P := by
    rw [innerSL_apply_apply, L2.inner_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ω hω ↦ by dsimp only; rw [hω])
  rwa [heq] at hcomp

/-- Directional derivative along `ε ↦ θ + ε • η` at `ε = 0`. -/
theorem HasLionsDerivOnSpace.hasDerivAt_add_smul_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : HasLionsDerivOnSpace P f df) (θ η : Lp E 2 P) :
    HasDerivAt (fun ε : ℝ ↦ wassersteinLift P f (θ + ε • η))
      (∫ ω, ⟪df (wassersteinLawOfLp P θ) (θ ω), η ω⟫ ∂P) 0 := by
  simpa using hf.hasDerivAt_add_smul θ η 0

/-- Two Lions derivatives of the same functional agree `P`-almost everywhere along every `θ`. -/
theorem HasLionsDerivOnSpace.ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {df₁ df₂ : TauCeti.WassersteinSpace 2 E → E → E}
    (h₁ : HasLionsDerivOnSpace P f df₁) (h₂ : HasLionsDerivOnSpace P f df₂) (θ : Lp E 2 P) :
    (fun ω ↦ df₁ (wassersteinLawOfLp P θ) (θ ω)) =ᵐ[P]
      (fun ω ↦ df₂ (wassersteinLawOfLp P θ) (θ ω)) := by
  obtain ⟨hm₁, hf₁⟩ := h₁ θ
  obtain ⟨hm₂, hf₂⟩ := h₂ θ
  have huniq : innerSL ℝ (hm₁.toLp _) = innerSL ℝ (hm₂.toLp _) := hf₁.unique hf₂
  have h0 : ⟪hm₁.toLp _ - hm₂.toLp _, hm₁.toLp _ - hm₂.toLp _⟫ = 0 := by
    rw [inner_sub_left, ← innerSL_apply_apply, ← innerSL_apply_apply, huniq, sub_self]
  filter_upwards [hm₁.coeFn_toLp, hm₂.coeFn_toLp,
    Lp.ext_iff.1 (sub_eq_zero.1 (inner_self_eq_zero.1 h0))] with ω hω₁ hω₂ hω
  rw [← hω₁, ← hω₂, hω]

/-- A constant functional on `TauCeti.WassersteinSpace 2 E` has zero Lions derivative. -/
theorem hasLionsDerivOnSpace_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    HasLionsDerivOnSpace P (fun _ : TauCeti.WassersteinSpace 2 E ↦ c) (fun _ _ ↦ 0) := fun θ ↦ by
  refine ⟨memLp_const 0, ?_⟩
  have hzero : (memLp_const (0 : E) : MemLp (fun _ : Ω ↦ (0 : E)) 2 P).toLp _ = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_const (0 : E)).coeFn_toLp, Lp.coeFn_zero E 2 P] with ω h₁ h₂
    rw [h₁, h₂, Pi.zero_apply]
  rw [hzero, map_zero]; exact hasFDerivAt_const c θ

/-- Sum rule for the Lions L-derivative. -/
theorem HasLionsDerivOnSpace.add {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : TauCeti.WassersteinSpace 2 E → ℝ} {df dg : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : HasLionsDerivOnSpace P f df) (hg : HasLionsDerivOnSpace P g dg) :
    HasLionsDerivOnSpace P (fun μ ↦ f μ + g μ) (fun μ y ↦ df μ y + dg μ y) := fun θ ↦ by
  obtain ⟨hmf, hff⟩ := hf θ
  obtain ⟨hmg, hfg⟩ := hg θ
  refine ⟨hmf.add hmg, ?_⟩
  change HasFDerivAt _ (innerSL ℝ ((hmf.add hmg).toLp (_ + _))) θ
  rw [MemLp.toLp_add hmf hmg, map_add]; exact hff.add hfg

/-- Scalar multiplication rule for the Lions L-derivative. -/
theorem HasLionsDerivOnSpace.const_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : HasLionsDerivOnSpace P f df) (c : ℝ) :
    HasLionsDerivOnSpace P (fun μ ↦ c * f μ) (fun μ y ↦ c • df μ y) := fun θ ↦ by
  obtain ⟨hmf, hff⟩ := hf θ
  refine ⟨hmf.const_smul c, ?_⟩
  change HasFDerivAt _ (innerSL ℝ ((hmf.const_smul c).toLp (c • _))) θ
  rw [MemLp.toLp_const_smul c hmf, map_smul]; exact hff.const_mul c

/-- Negation rule for the Lions L-derivative. -/
theorem HasLionsDerivOnSpace.neg {P : Measure Ω} [IsProbabilityMeasure P]
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : HasLionsDerivOnSpace P f df) :
    HasLionsDerivOnSpace P (fun μ ↦ -f μ) (fun μ y ↦ -df μ y) := by
  simpa using hf.const_mul (-1)

/-- Difference rule for the Lions L-derivative. -/
theorem HasLionsDerivOnSpace.sub {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : TauCeti.WassersteinSpace 2 E → ℝ} {df dg : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : HasLionsDerivOnSpace P f df) (hg : HasLionsDerivOnSpace P g dg) :
    HasLionsDerivOnSpace P (fun μ ↦ f μ - g μ) (fun μ y ↦ df μ y - dg μ y) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Product rule for the Lions L-derivative. -/
theorem HasLionsDerivOnSpace.mul {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : TauCeti.WassersteinSpace 2 E → ℝ} {df dg : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : HasLionsDerivOnSpace P f df) (hg : HasLionsDerivOnSpace P g dg) :
    HasLionsDerivOnSpace P (fun μ ↦ f μ * g μ)
      (fun μ y ↦ g μ • df μ y + f μ • dg μ y) := fun θ ↦ by
  obtain ⟨hmf, hff⟩ := hf θ
  obtain ⟨hmg, hfg⟩ := hg θ
  refine ⟨(hmf.const_smul _).add (hmg.const_smul _), ?_⟩
  change HasFDerivAt _ (innerSL ℝ (((hmf.const_smul _).add (hmg.const_smul _)).toLp
    ((g (wassersteinLawOfLp P θ) • _) + (f (wassersteinLawOfLp P θ) • _)))) θ
  rw [MemLp.toLp_add (hmf.const_smul _) (hmg.const_smul _),
    MemLp.toLp_const_smul _ hmf, MemLp.toLp_const_smul _ hmg, map_add, map_smul, map_smul,
    add_comm]
  exact hff.mul hfg

variable [CompleteSpace E] [SecondCountableTopology E]

/-- `IsLionsC1On P f df` is the Lions `C¹(P₂(E))` regularity class: `f` is continuous,
`df : P₂(E) × E → E` is jointly continuous, and `df` is the Lions L-derivative of `f` on `P`. -/
@[expose] def IsLionsC1On (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (df : TauCeti.WassersteinSpace 2 E → E → E) : Prop :=
  Continuous f ∧ Continuous (Function.uncurry df) ∧ HasLionsDerivOnSpace P f df

theorem isLionsC1On_def (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (df : TauCeti.WassersteinSpace 2 E → E → E) :
    IsLionsC1On P f df =
      (Continuous f ∧ Continuous (Function.uncurry df) ∧ HasLionsDerivOnSpace P f df) := rfl

@[grind =]
theorem isLionsC1On_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (f : TauCeti.WassersteinSpace 2 E → ℝ) (df : TauCeti.WassersteinSpace 2 E → E → E) :
    IsLionsC1On P f df ↔
      Continuous f ∧ Continuous (Function.uncurry df) ∧ HasLionsDerivOnSpace P f df := Iff.rfl

/-- Fundamental theorem of calculus along `t ↦ θ + t • η` for a `C¹` Lions functional whose
directional derivative is continuous on `[a, b]`. -/
theorem IsLionsC1On.sub_eq_integral_deriv {P : Measure Ω} [IsProbabilityMeasure P]
    {f : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hf : IsLionsC1On P f df) (θ η : Lp E 2 P) {a b : ℝ}
    (hcont : ContinuousOn (fun t : ℝ ↦
      ∫ ω, ⟪df (wassersteinLawOfLp P (θ + t • η)) ((θ + t • η) ω), η ω⟫ ∂P) (Set.uIcc a b)) :
    wassersteinLift P f (θ + b • η) - wassersteinLift P f (θ + a • η) =
      ∫ t in a..b, ∫ ω, ⟪df (wassersteinLawOfLp P (θ + t • η)) ((θ + t • η) ω), η ω⟫ ∂P :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hf.2.2.hasDerivAt_add_smul θ η t) hcont.intervalIntegrable).symm

end LionsDeriv

/-! ### Higher-order, mixed spatial-measure, and time-measure Lions regularity classes -/

section LionsClasses

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "P₂(" d ")" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "M(" d ")" => Matrix (Fin d) (Fin d) ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The Lions `C²(P₂(ℝᵈ))` regularity class: `f` is `C¹`, every coordinate `μ ↦ [∂_μ f]_i(μ; x)`
belongs to `C¹` with Lions derivative given by row `i` of `d2f μ x y`, `y ↦ df μ y` is
differentiable with Jacobian `dxdf μ y`, and both `dxdf` and `d2f` are jointly continuous. -/
@[expose] def IsLionsC2On (P : Measure Ω) [IsProbabilityMeasure P] (f : P₂(d) → ℝ)
    (df : P₂(d) → E(d) → E(d)) (dxdf : P₂(d) → E(d) → M(d))
    (d2f : P₂(d) → E(d) → E(d) → M(d)) : Prop :=
  IsLionsC1On P f df ∧
  (∀ (i : Fin d) (x : E(d)),
    IsLionsC1On P (fun μ ↦ df μ x i) (fun μ y ↦ WithLp.toLp 2 (fun j ↦ d2f μ x y i j))) ∧
  (∀ μ x, HasFDerivAt (df μ) (Matrix.toEuclideanLin (dxdf μ x)).toContinuousLinearMap x) ∧
  Continuous (Function.uncurry dxdf) ∧
  Continuous (fun p : P₂(d) × E(d) × E(d) ↦ d2f p.1 p.2.1 p.2.2)

theorem isLionsC2On_def (P : Measure Ω) [IsProbabilityMeasure P] (f : P₂(d) → ℝ)
    (df : P₂(d) → E(d) → E(d)) (dxdf : P₂(d) → E(d) → M(d))
    (d2f : P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsC2On P f df dxdf d2f = (IsLionsC1On P f df ∧
      (∀ (i : Fin d) (x : E(d)),
        IsLionsC1On P (fun μ ↦ df μ x i) (fun μ y ↦ WithLp.toLp 2 (fun j ↦ d2f μ x y i j))) ∧
      (∀ μ x, HasFDerivAt (df μ) (Matrix.toEuclideanLin (dxdf μ x)).toContinuousLinearMap x) ∧
      Continuous (Function.uncurry dxdf) ∧
      Continuous (fun p : P₂(d) × E(d) × E(d) ↦ d2f p.1 p.2.1 p.2.2)) := rfl

@[grind =]
theorem isLionsC2On_iff (P : Measure Ω) [IsProbabilityMeasure P] (f : P₂(d) → ℝ)
    (df : P₂(d) → E(d) → E(d)) (dxdf : P₂(d) → E(d) → M(d))
    (d2f : P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsC2On P f df dxdf d2f ↔ IsLionsC1On P f df ∧
      (∀ (i : Fin d) (x : E(d)),
        IsLionsC1On P (fun μ ↦ df μ x i) (fun μ y ↦ WithLp.toLp 2 (fun j ↦ d2f μ x y i j))) ∧
      (∀ μ x, HasFDerivAt (df μ) (Matrix.toEuclideanLin (dxdf μ x)).toContinuousLinearMap x) ∧
      Continuous (Function.uncurry dxdf) ∧
      Continuous (fun p : P₂(d) × E(d) × E(d) ↦ d2f p.1 p.2.1 p.2.2) := Iff.rfl

/-- The mixed spatial-measure regularity class `C^{1,1}(ℝᵈ × P₂(ℝᵈ))`. -/
@[expose] def IsLionsMixedC11On (P : Measure Ω) [IsProbabilityMeasure P] (f : E(d) → P₂(d) → ℝ)
    (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d)) : Prop :=
  Continuous (Function.uncurry f) ∧ (∀ x, IsLionsC1On P (f x) (dμf x)) ∧
  (∀ x μ, HasFDerivAt (fun x' ↦ f x' μ) (innerSL ℝ (dxf x μ)) x) ∧
  Continuous (Function.uncurry dxf) ∧
  Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dμf p.1 p.2.1 p.2.2)

theorem isLionsMixedC11On_def (P : Measure Ω) [IsProbabilityMeasure P] (f : E(d) → P₂(d) → ℝ)
    (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d)) :
    IsLionsMixedC11On P f dxf dμf = (Continuous (Function.uncurry f) ∧
      (∀ x, IsLionsC1On P (f x) (dμf x)) ∧
      (∀ x μ, HasFDerivAt (fun x' ↦ f x' μ) (innerSL ℝ (dxf x μ)) x) ∧
      Continuous (Function.uncurry dxf) ∧
      Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dμf p.1 p.2.1 p.2.2)) := rfl

@[grind =]
theorem isLionsMixedC11On_iff (P : Measure Ω) [IsProbabilityMeasure P] (f : E(d) → P₂(d) → ℝ)
    (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d)) :
    IsLionsMixedC11On P f dxf dμf ↔ Continuous (Function.uncurry f) ∧
      (∀ x, IsLionsC1On P (f x) (dμf x)) ∧
      (∀ x μ, HasFDerivAt (fun x' ↦ f x' μ) (innerSL ℝ (dxf x μ)) x) ∧
      Continuous (Function.uncurry dxf) ∧
      Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dμf p.1 p.2.1 p.2.2) := Iff.rfl

/-- The mixed second-order regularity class `C^{2,2}(ℝᵈ × P₂(ℝᵈ))`. Here `dxμf x μ y i j`
encodes `∂_{x^j} [∂_μ f]_i(x, μ; y)` and `dμxf x μ y i j` encodes `[∂_μ (∂_{x^j} f)]_i(x, μ; y)`. -/
@[expose] def IsLionsMixedC22On (P : Measure Ω) [IsProbabilityMeasure P]
    (f : E(d) → P₂(d) → ℝ) (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d))
    (dxxf : E(d) → P₂(d) → M(d)) (dxμf dμxf dyμf : E(d) → P₂(d) → E(d) → M(d))
    (dμμf : E(d) → P₂(d) → E(d) → E(d) → M(d)) : Prop :=
  IsLionsMixedC11On P f dxf dμf ∧
  (∀ j : Fin d, IsLionsMixedC11On P (fun x μ ↦ dxf x μ j)
    (fun x μ ↦ WithLp.toLp 2 (fun i ↦ dxxf x μ j i))
    (fun x μ y ↦ WithLp.toLp 2 (fun i ↦ dμxf x μ y i j))) ∧
  (∀ (i : Fin d) (y : E(d)), IsLionsMixedC11On P (fun x μ ↦ dμf x μ y i)
    (fun x μ ↦ WithLp.toLp 2 (fun j ↦ dxμf x μ y i j))
    (fun x μ z ↦ WithLp.toLp 2 (fun j ↦ dμμf x μ y z i j))) ∧
  (∀ x μ y, HasFDerivAt (dμf x μ) (Matrix.toEuclideanLin (dyμf x μ y)).toContinuousLinearMap y) ∧
  Continuous (Function.uncurry dxxf) ∧
  Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dxμf p.1 p.2.1 p.2.2) ∧
  Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dμxf p.1 p.2.1 p.2.2) ∧
  Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dyμf p.1 p.2.1 p.2.2) ∧
  Continuous (fun p : E(d) × P₂(d) × E(d) × E(d) ↦ dμμf p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem isLionsMixedC22On_def (P : Measure Ω) [IsProbabilityMeasure P]
    (f : E(d) → P₂(d) → ℝ) (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d))
    (dxxf : E(d) → P₂(d) → M(d)) (dxμf dμxf dyμf : E(d) → P₂(d) → E(d) → M(d))
    (dμμf : E(d) → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsMixedC22On P f dxf dμf dxxf dxμf dμxf dyμf dμμf =
      (IsLionsMixedC11On P f dxf dμf ∧
        (∀ j : Fin d, IsLionsMixedC11On P (fun x μ ↦ dxf x μ j)
          (fun x μ ↦ WithLp.toLp 2 (fun i ↦ dxxf x μ j i))
          (fun x μ y ↦ WithLp.toLp 2 (fun i ↦ dμxf x μ y i j))) ∧
        (∀ (i : Fin d) (y : E(d)), IsLionsMixedC11On P (fun x μ ↦ dμf x μ y i)
          (fun x μ ↦ WithLp.toLp 2 (fun j ↦ dxμf x μ y i j))
          (fun x μ z ↦ WithLp.toLp 2 (fun j ↦ dμμf x μ y z i j))) ∧
        (∀ x μ y,
          HasFDerivAt (dμf x μ) (Matrix.toEuclideanLin (dyμf x μ y)).toContinuousLinearMap y) ∧
        Continuous (Function.uncurry dxxf) ∧
        Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dxμf p.1 p.2.1 p.2.2) ∧
        Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dμxf p.1 p.2.1 p.2.2) ∧
        Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dyμf p.1 p.2.1 p.2.2) ∧
        Continuous (fun p : E(d) × P₂(d) × E(d) × E(d) ↦ dμμf p.1 p.2.1 p.2.2.1 p.2.2.2)) := rfl

@[grind =]
theorem isLionsMixedC22On_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (f : E(d) → P₂(d) → ℝ) (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d))
    (dxxf : E(d) → P₂(d) → M(d)) (dxμf dμxf dyμf : E(d) → P₂(d) → E(d) → M(d))
    (dμμf : E(d) → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsMixedC22On P f dxf dμf dxxf dxμf dμxf dyμf dμμf ↔
      IsLionsMixedC11On P f dxf dμf ∧
      (∀ j : Fin d, IsLionsMixedC11On P (fun x μ ↦ dxf x μ j)
        (fun x μ ↦ WithLp.toLp 2 (fun i ↦ dxxf x μ j i))
        (fun x μ y ↦ WithLp.toLp 2 (fun i ↦ dμxf x μ y i j))) ∧
      (∀ (i : Fin d) (y : E(d)), IsLionsMixedC11On P (fun x μ ↦ dμf x μ y i)
        (fun x μ ↦ WithLp.toLp 2 (fun j ↦ dxμf x μ y i j))
        (fun x μ z ↦ WithLp.toLp 2 (fun j ↦ dμμf x μ y z i j))) ∧
      (∀ x μ y,
        HasFDerivAt (dμf x μ) (Matrix.toEuclideanLin (dyμf x μ y)).toContinuousLinearMap y) ∧
      Continuous (Function.uncurry dxxf) ∧
      Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dxμf p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dμxf p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : E(d) × P₂(d) × E(d) ↦ dyμf p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : E(d) × P₂(d) × E(d) × E(d) ↦ dμμf p.1 p.2.1 p.2.2.1 p.2.2.2) := Iff.rfl

/-- The locally uniformly bounded mixed second-order class `C^{2,2}_{b,loc}(ℝᵈ × P₂(ℝᵈ))`:
all first- and second-order derivatives are locally bounded in `(x, μ)` uniformly in `(y, z)`. -/
@[expose] def IsLionsMixedC22LocOn (P : Measure Ω) [IsProbabilityMeasure P]
    (f : E(d) → P₂(d) → ℝ) (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d))
    (dxxf : E(d) → P₂(d) → M(d)) (dxμf dμxf dyμf : E(d) → P₂(d) → E(d) → M(d))
    (dμμf : E(d) → P₂(d) → E(d) → E(d) → M(d)) : Prop :=
  IsLionsMixedC22On P f dxf dμf dxxf dxμf dμxf dyμf dμμf ∧
  ∀ x₀ μ₀, ∃ U ∈ 𝓝 (x₀, μ₀), ∃ C : ℝ, ∀ p ∈ U, ∀ y z i j,
    ‖dxf p.1 p.2‖ ≤ C ∧ ‖dμf p.1 p.2 y‖ ≤ C ∧ |dxxf p.1 p.2 i j| ≤ C ∧
    |dxμf p.1 p.2 y i j| ≤ C ∧ |dμxf p.1 p.2 y i j| ≤ C ∧ |dyμf p.1 p.2 y i j| ≤ C ∧
    |dμμf p.1 p.2 y z i j| ≤ C

theorem isLionsMixedC22LocOn_def (P : Measure Ω) [IsProbabilityMeasure P]
    (f : E(d) → P₂(d) → ℝ) (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d))
    (dxxf : E(d) → P₂(d) → M(d)) (dxμf dμxf dyμf : E(d) → P₂(d) → E(d) → M(d))
    (dμμf : E(d) → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsMixedC22LocOn P f dxf dμf dxxf dxμf dμxf dyμf dμμf =
      (IsLionsMixedC22On P f dxf dμf dxxf dxμf dμxf dyμf dμμf ∧
        ∀ x₀ μ₀, ∃ U ∈ 𝓝 (x₀, μ₀), ∃ C : ℝ, ∀ p ∈ U, ∀ y z i j,
          ‖dxf p.1 p.2‖ ≤ C ∧ ‖dμf p.1 p.2 y‖ ≤ C ∧ |dxxf p.1 p.2 i j| ≤ C ∧
          |dxμf p.1 p.2 y i j| ≤ C ∧ |dμxf p.1 p.2 y i j| ≤ C ∧ |dyμf p.1 p.2 y i j| ≤ C ∧
          |dμμf p.1 p.2 y z i j| ≤ C) := rfl

@[grind =]
theorem isLionsMixedC22LocOn_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (f : E(d) → P₂(d) → ℝ) (dxf : E(d) → P₂(d) → E(d)) (dμf : E(d) → P₂(d) → E(d) → E(d))
    (dxxf : E(d) → P₂(d) → M(d)) (dxμf dμxf dyμf : E(d) → P₂(d) → E(d) → M(d))
    (dμμf : E(d) → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsMixedC22LocOn P f dxf dμf dxxf dxμf dμxf dyμf dμμf ↔
      IsLionsMixedC22On P f dxf dμf dxxf dxμf dμxf dyμf dμμf ∧
      ∀ x₀ μ₀, ∃ U ∈ 𝓝 (x₀, μ₀), ∃ C : ℝ, ∀ p ∈ U, ∀ y z i j,
        ‖dxf p.1 p.2‖ ≤ C ∧ ‖dμf p.1 p.2 y‖ ≤ C ∧ |dxxf p.1 p.2 i j| ≤ C ∧
        |dxμf p.1 p.2 y i j| ≤ C ∧ |dμxf p.1 p.2 y i j| ≤ C ∧ |dyμf p.1 p.2 y i j| ≤ C ∧
        |dμμf p.1 p.2 y z i j| ≤ C := Iff.rfl

/-- The parabolic time-measure regularity class `C^{1,2}([0, T] × P₂(ℝᵈ))`. -/
@[expose] def IsLionsTimeC12On (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) : Prop :=
  ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∀ t ∈ Set.Icc 0 T, IsLionsC2On P (f t) (dμf t) (dxμf t) (dμμf t)) ∧
  (∀ μ, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ f s μ) (dtf t μ) (Set.Icc 0 T) t) ∧
  ContinuousOn (Function.uncurry dtf) (Set.Icc 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dμf p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dxμf p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × P₂(d) × E(d) × E(d) ↦ dμμf p.1 p.2.1 p.2.2.1 p.2.2.2)
    (Set.Icc 0 T ×ˢ Set.univ)

theorem isLionsTimeC12On_def (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsTimeC12On P T f dtf dμf dxμf dμμf =
      (ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, IsLionsC2On P (f t) (dμf t) (dxμf t) (dμμf t)) ∧
        (∀ μ, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ f s μ) (dtf t μ) (Set.Icc 0 T) t) ∧
        ContinuousOn (Function.uncurry dtf) (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dμf p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dxμf p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × P₂(d) × E(d) × E(d) ↦ dμμf p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Icc 0 T ×ˢ Set.univ)) := rfl

@[grind =]
theorem isLionsTimeC12On_iff (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsTimeC12On P T f dtf dμf dxμf dμμf ↔
      ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc 0 T, IsLionsC2On P (f t) (dμf t) (dxμf t) (dμμf t)) ∧
      (∀ μ, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ f s μ) (dtf t μ) (Set.Icc 0 T) t) ∧
      ContinuousOn (Function.uncurry dtf) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dμf p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dxμf p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × P₂(d) × E(d) × E(d) ↦ dμμf p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Set.Icc 0 T ×ˢ Set.univ) := Iff.rfl

/-- The globally bounded parabolic class `C^{1,2}_b([0, T] × P₂(ℝᵈ))`. -/
@[expose] def IsLionsTimeC12BddOn (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) : Prop :=
  IsLionsTimeC12On P T f dtf dμf dxμf dμμf ∧
  ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ μ x y i j,
    |dtf t μ| ≤ C ∧ ‖dμf t μ x‖ ≤ C ∧ |dxμf t μ x i j| ≤ C ∧ |dμμf t μ x y i j| ≤ C

theorem isLionsTimeC12BddOn_def (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsTimeC12BddOn P T f dtf dμf dxμf dμμf =
      (IsLionsTimeC12On P T f dtf dμf dxμf dμμf ∧
        ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ μ x y i j,
          |dtf t μ| ≤ C ∧ ‖dμf t μ x‖ ≤ C ∧ |dxμf t μ x i j| ≤ C ∧ |dμμf t μ x y i j| ≤ C) := rfl

@[grind =]
theorem isLionsTimeC12BddOn_iff (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsTimeC12BddOn P T f dtf dμf dxμf dμμf ↔
      IsLionsTimeC12On P T f dtf dμf dxμf dμμf ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ μ x y i j,
        |dtf t μ| ≤ C ∧ ‖dμf t μ x‖ ≤ C ∧ |dxμf t μ x i j| ≤ C ∧ |dμμf t μ x y i j| ≤ C := Iff.rfl

/-- The locally uniformly bounded parabolic class `C^{1,2}_{b,loc}([0, T] × P₂(ℝᵈ))`:
the derivatives are locally bounded in `μ` uniformly in `(t, x, y)`. -/
@[expose] def IsLionsTimeC12LocOn (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) : Prop :=
  IsLionsTimeC12On P T f dtf dμf dxμf dμμf ∧
  ∀ μ₀, ∃ U ∈ 𝓝 μ₀, ∃ C : ℝ, ∀ μ ∈ U, ∀ t ∈ Set.Icc 0 T, ∀ x y i j,
    |dtf t μ| ≤ C ∧ ‖dμf t μ x‖ ≤ C ∧ |dxμf t μ x i j| ≤ C ∧ |dμμf t μ x y i j| ≤ C

theorem isLionsTimeC12LocOn_def (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsTimeC12LocOn P T f dtf dμf dxμf dμμf =
      (IsLionsTimeC12On P T f dtf dμf dxμf dμμf ∧
        ∀ μ₀, ∃ U ∈ 𝓝 μ₀, ∃ C : ℝ, ∀ μ ∈ U, ∀ t ∈ Set.Icc 0 T, ∀ x y i j,
          |dtf t μ| ≤ C ∧ ‖dμf t μ x‖ ≤ C ∧ |dxμf t μ x i j| ≤ C ∧ |dμμf t μ x y i j| ≤ C) := rfl

@[grind =]
theorem isLionsTimeC12LocOn_iff (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ)
    (f dtf : ℝ → P₂(d) → ℝ) (dμf : ℝ → P₂(d) → E(d) → E(d))
    (dxμf : ℝ → P₂(d) → E(d) → M(d)) (dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)) :
    IsLionsTimeC12LocOn P T f dtf dμf dxμf dμμf ↔
      IsLionsTimeC12On P T f dtf dμf dxμf dμμf ∧
      ∀ μ₀, ∃ U ∈ 𝓝 μ₀, ∃ C : ℝ, ∀ μ ∈ U, ∀ t ∈ Set.Icc 0 T, ∀ x y i j,
        |dtf t μ| ≤ C ∧ ‖dμf t μ x‖ ≤ C ∧ |dxμf t μ x i j| ≤ C ∧ |dμμf t μ x y i j| ≤ C := Iff.rfl

/-- Every globally bounded parabolic Lions `C^{1,2}_b` functional is locally uniformly bounded. -/
theorem IsLionsTimeC12BddOn.toLoc {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
    {f dtf : ℝ → P₂(d) → ℝ} {dμf : ℝ → P₂(d) → E(d) → E(d)}
    {dxμf : ℝ → P₂(d) → E(d) → M(d)} {dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)}
    (h : IsLionsTimeC12BddOn P T f dtf dμf dxμf dμμf) :
    IsLionsTimeC12LocOn P T f dtf dμf dxμf dμμf :=
  ⟨h.1, fun _ ↦ let ⟨C, hC⟩ := h.2; ⟨Set.univ, Filter.univ_mem, C,
    fun μ _ t ht x y i j ↦ hC t ht μ x y i j⟩⟩

end LionsClasses

/-! ### Mixed partial-derivative commutativity (`∂_x ∂_μ = ∂_μ ∂_x` and `∂_t ∂_μ = ∂_μ ∂_t`) -/

section Commutativity

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "P₂(" d ")" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "M(" d ")" => Matrix (Fin d) (Fin d) ℝ

private lemma ae_eq_of_forall_measurableSet_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g₁ g₂ : Ω → ℝ}
    (hg₁ : Integrable g₁ P) (hg₂ : Integrable g₂ P)
    (h : ∀ s : Set Ω, MeasurableSet s → ∫ ω in s, g₁ ω ∂P = ∫ ω in s, g₂ ω ∂P) :
    g₁ =ᵐ[P] g₂ :=
  Integrable.ae_eq_of_forall_setIntegral_eq g₁ g₂ hg₁ hg₂ fun s hs _ ↦ h s hs

private lemma matrix_ae_eq_of_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {A B : Ω → M(d)} (h : ∀ i j : Fin d, (fun ω ↦ A ω i j) =ᵐ[P] (fun ω ↦ B ω i j)) :
    A =ᵐ[P] B := by
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h i)] with ω hω
  ext i j
  exact hω i j

private lemma vector_ae_eq_of_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {u v : Ω → E(d)} (h : ∀ i : Fin d, (fun ω ↦ u ω i) =ᵐ[P] (fun ω ↦ v ω i)) :
    u =ᵐ[P] v := by
  filter_upwards [ae_all_iff.2 h] with ω hω
  ext i
  exact hω i

private lemma abs_le_of_mem_uIcc_zero_mul {s σ a : ℝ} (hσ : |σ| = 1) (ha : 0 ≤ a)
    (hs : s ∈ Set.uIcc 0 (σ * a)) : |s| ≤ a := by
  rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hσa : |σ * a| = a := by rw [abs_mul, hσ, one_mul, abs_of_nonneg ha]
    exact abs_le.2 ⟨by linarith, h2.trans (le_abs_self _ |>.trans_eq hσa)⟩
  · have hσa : -a ≤ σ * a := by
      have := neg_abs_le (σ * a)
      rwa [abs_mul, hσ, one_mul, abs_of_nonneg ha] at this
    exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma continuous_coord {X : Type*} [TopologicalSpace X] {d : ℕ} (i : Fin d)
    {g : X → E(d)} (hg : Continuous g) : Continuous (fun x ↦ g x i) :=
  (EuclideanSpace.proj i).continuous.comp hg

private lemma continuousOn_coord {X : Type*} [TopologicalSpace X] {d : ℕ} (i : Fin d)
    {g : X → E(d)} {s : Set X} (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ g x i) s :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hg

private lemma eq_of_double_integral_eq {δ : ℝ} (hδ : 0 < δ) {F₁ F₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContinuousOn (Function.uncurry F₁) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hc₂ : ContinuousOn (Function.uncurry F₂) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hsign : ℝ) (hhsign : |hsign| = 1)
    (hint : ∀ a ∈ Set.Ioo 0 δ,
      ∫ s in (0 : ℝ)..(hsign * a), ∫ t in (0 : ℝ)..a, F₁ s t =
        ∫ s in (0 : ℝ)..(hsign * a), ∫ t in (0 : ℝ)..a, F₂ s t) :
    F₁ 0 0 = F₂ 0 0 := by
  by_contra hne
  set D : ℝ × ℝ → ℝ := fun p ↦ F₁ p.1 p.2 - F₂ p.1 p.2
  have hDcont : ContinuousOn D (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) := hc₁.sub hc₂
  have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ :=
    ⟨⟨by linarith, hδ.le⟩, ⟨by linarith, hδ.le⟩⟩
  set ε := |D (0, 0)| / 2
  have hε : 0 < ε := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  obtain ⟨η, hη, hnear⟩ := Metric.continuousOn_iff.1 hDcont (0, 0) h0mem ε hε
  set a := min (δ / 2) (η / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ) (half_pos hη)
  have ha_lt_δ : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ha_lt_η : a < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have huIcc_s : Set.uIcc 0 (hsign * a) ⊆ Set.Icc (-δ) δ := fun s hs ↦
    abs_le.1 ((abs_le_of_mem_uIcc_zero_mul hhsign ha_pos.le hs).trans ha_lt_δ.le)
  have huIcc_t : Set.uIcc 0 a ⊆ Set.Icc (-δ) δ := by
    rw [Set.uIcc_of_le ha_pos.le]
    exact fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans ha_lt_δ.le⟩
  have hsub : ∀ s ∈ Set.uIcc 0 (hsign * a), ∀ t ∈ Set.uIcc 0 a, |D (s, t) - D (0, 0)| ≤ ε := by
    intro s hs t ht
    refine (hnear (s, t) ⟨huIcc_s hs, huIcc_t ht⟩ ?_).le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    have hs_abs := abs_le_of_mem_uIcc_zero_mul hhsign ha_pos.le hs
    have ht_abs := abs_le_of_mem_uIcc_zero_mul (σ := 1) (by norm_num) ha_pos.le (by simpa using ht)
    exact max_lt (hs_abs.trans_lt ha_lt_η) (ht_abs.trans_lt ha_lt_η)
  have hcont_slice : ∀ G : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry G) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) →
      ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..a, G s t) (Set.uIcc 0 (hsign * a)) := by
    intro G hG s₀ hs₀
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -δ) (b := δ) |>.prod
      (isCompact_Icc (a := -δ) (b := δ))).bddAbove_image (continuous_norm.comp_continuousOn hG)
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hG.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨huIcc_s hs, huIcc_t ht⟩).aestronglyMeasurable
        measurableSet_uIcc |>.mono_set Set.uIoc_subset_uIcc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact .of_forall fun t ht ↦ hB ⟨(s, t), ⟨huIcc_s hs, huIcc_t (Set.uIoc_subset_uIcc ht)⟩, rfl⟩
    · exact .of_forall fun t ht ↦ (hG.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨huIcc_s hs, huIcc_t (Set.uIoc_subset_uIcc ht)⟩) s₀ hs₀
  have hint_zero : ∫ s in (0 : ℝ)..(hsign * a), ∫ t in (0 : ℝ)..a, D (s, t) = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..(hsign * a), ∫ t in (0 : ℝ)..a, D (s, t) =
        ∫ s in (0 : ℝ)..(hsign * a),
          ((∫ t in (0 : ℝ)..a, F₁ s t) - ∫ t in (0 : ℝ)..a, F₂ s t) :=
      intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_sub
        (hc₁.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨huIcc_s hs, huIcc_t ht⟩).intervalIntegrable
        (hc₂.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨huIcc_s hs, huIcc_t ht⟩).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_sub
      (hcont_slice F₁ hc₁).intervalIntegrable (hcont_slice F₂ hc₂).intervalIntegrable,
      hint a ⟨ha_pos, ha_lt_δ⟩, sub_self]
  have hdiff_eq : -hsign * a ^ 2 * D (0, 0) =
      ∫ s in (0 : ℝ)..(hsign * a), ∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0)) := by
    have hcongr : ∫ s in (0 : ℝ)..(hsign * a), ∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0)) =
        ∫ s in (0 : ℝ)..(hsign * a), ((∫ t in (0 : ℝ)..a, D (s, t)) - a * D (0, 0)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hiD : ContinuousOn (fun t ↦ D (s, t)) (Set.uIcc 0 a) :=
        hDcont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨huIcc_s hs, huIcc_t ht⟩
      rw [intervalIntegral.integral_sub hiD.intervalIntegrable intervalIntegrable_const]
      simp [intervalIntegral.integral_const]
    have hDslice := hcont_slice (fun s t ↦ D (s, t)) hDcont
    rw [hcongr, intervalIntegral.integral_sub hDslice.intervalIntegrable intervalIntegrable_const,
      hint_zero, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  have hnorm_bound : |∫ s in (0 : ℝ)..(hsign * a), ∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0))| ≤
      a ^ 2 * ε := by
    have hinner : ∀ s ∈ Set.uIoc 0 (hsign * a),
        |∫ t in (0 : ℝ)..a, (D (s, t) - D (0, 0))| ≤ a * ε := fun s hs ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := ε)
        fun t ht ↦ by
          rw [Real.norm_eq_abs]; exact hsub s (Set.uIoc_subset_uIcc hs) t (Set.uIoc_subset_uIcc ht)
      simpa [Real.norm_eq_abs, abs_of_pos ha_pos, mul_comm] using h1
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := hsign * a) (C := a * ε) fun s hs ↦ by rw [Real.norm_eq_abs]; exact hinner s hs
    rw [Real.norm_eq_abs, sub_zero, abs_mul, hhsign, one_mul, abs_of_pos ha_pos] at houter
    linarith
  have habs_lhs : |-hsign * a ^ 2 * D (0, 0)| = 2 * a ^ 2 * ε := by
    rw [abs_mul, abs_mul, abs_neg, hhsign, one_mul, abs_of_pos (sq_pos_of_pos ha_pos)]
    simp [ε]; ring
  rw [← hdiff_eq, habs_lhs] at hnorm_bound
  linarith [mul_pos (sq_pos_of_pos ha_pos) hε]

private lemma intervalIntegral_indicator_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b M : ℝ} (hM : 0 ≤ M) {A : Set Ω} (hA : MeasurableSet A)
    {g : ℝ → Ω → ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Set.uIoc a b)).prod P))
    (hbdd : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.uIoc a b)).prod P), |g p.1 p.2| ≤ M) :
    ∫ s in a..b, (∫ ω in A, g s ω ∂P) = ∫ ω, (∫ s in a..b, A.indicator (g s) ω) ∂P := by
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
  have hswap : Integrable (Function.uncurry fun s ω ↦ A.indicator (g s) ω)
      ((volume.restrict (Set.uIoc a b)).prod P) := by
    refine (integrable_const M).mono' ?_ (hbdd.mono fun p hp ↦ ?_)
    · have heq : (Function.uncurry fun s ω ↦ A.indicator (g s) ω) =
          (Prod.snd ⁻¹' A).indicator (Function.uncurry g) := by
        ext ⟨s, ω⟩; by_cases hω : ω ∈ A <;> simp [Function.uncurry, hω]
      rw [heq]
      exact hmeas.indicator (hA.preimage measurable_snd)
    · by_cases hp2 : p.2 ∈ A
      · change ‖A.indicator (g p.1) p.2‖ ≤ M
        rw [Set.indicator_of_mem hp2, Real.norm_eq_abs]; exact hp
      · change ‖A.indicator (g p.1) p.2‖ ≤ M
        rw [Set.indicator_of_notMem hp2, norm_zero]; exact hM
  simp_rw [fun s ↦ (integral_indicator (μ := P) (f := g s) hA).symm]
  exact intervalIntegral_integral_swap hswap

private lemma continuousOn_slice_right {δ₁ δ₂ : ℝ} {F : ℝ → ℝ → ℝ}
    (hcF : ContinuousOn (Function.uncurry F) (Set.Icc (-δ₁) δ₁ ×ˢ Set.Icc (-δ₂) δ₂))
    {s₁ r : ℝ} (hs₁ : Set.uIcc 0 s₁ ⊆ Set.Icc (-δ₁) δ₁)
    (hr : Set.uIcc 0 r ⊆ Set.Icc (-δ₂) δ₂) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..s₁, F s t) (Set.uIcc 0 r) := by
  intro t₀ ht₀
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -δ₁) (b := δ₁) |>.prod
    (isCompact_Icc (a := -δ₂) (b := δ₂))).bddAbove_image (continuous_norm.comp_continuousOn hcF)
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hcF.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs₁ hs, hr ht⟩).aestronglyMeasurable
      measurableSet_uIcc |>.mono_set Set.uIoc_subset_uIcc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact .of_forall fun s hs ↦ hB ⟨(s, t), ⟨hs₁ (Set.uIoc_subset_uIcc hs), hr ht⟩, rfl⟩
  · exact .of_forall fun s hs ↦ (hcF.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hs₁ (Set.uIoc_subset_uIcc hs), hr ht⟩) t₀ ht₀

/-- **Commutativity of spatial and Lions measure derivatives**: for any
`f ∈ C^{2,2}_{b,loc}(ℝᵈ × P₂(ℝᵈ))`, `x ∈ ℝᵈ`, and `θ₀ ∈ L²(P; ℝᵈ)`,
`∂_x ∂_μ f(x, law θ₀; θ₀) = ∂_μ ∂_x f(x, law θ₀; θ₀)` holds `P`-almost everywhere. -/
theorem lions_commute_x_mu_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {f : E(d) → P₂(d) → ℝ} {dxf : E(d) → P₂(d) → E(d)} {dμf : E(d) → P₂(d) → E(d) → E(d)}
    {dxxf : E(d) → P₂(d) → M(d)} {dxμf dμxf dyμf : E(d) → P₂(d) → E(d) → M(d)}
    {dμμf : E(d) → P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsMixedC22LocOn P f dxf dμf dxxf dxμf dμxf dyμf dμμf)
    (x : E(d)) (θ₀ : Lp (E(d)) 2 P) :
    (fun ω ↦ dxμf x (wassersteinLawOfLp P θ₀) (θ₀ ω)) =ᵐ[P]
      (fun ω ↦ dμxf x (wassersteinLawOfLp P θ₀) (θ₀ ω)) := by
  rcases hf with ⟨⟨hc11, hdxf_c11, hdμf_c11, _, _, hcont_dxμ, hcont_dμx, _, _⟩, hloc⟩
  refine matrix_ae_eq_of_entry fun i j ↦ ?_
  set μ₀ := wassersteinLawOfLp P θ₀
  obtain ⟨U, hU, C, hC⟩ := hloc x μ₀
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨Ux, hUx, Uμ, hUμ, hsubU⟩ := hU
  obtain ⟨rx, hrx, hballx⟩ := Metric.mem_nhds_iff.1 hUx
  obtain ⟨rμ, hrμ, hballμ⟩ := Metric.mem_nhds_iff.1 hUμ
  have hx0_mem : (x, μ₀) ∈ U :=
    hsubU ⟨hballx (Metric.mem_ball_self hrx), hballμ (Metric.mem_ball_self hrμ)⟩
  have hC0 : 0 ≤ C + 1 := by
    linarith [(hC (x, μ₀) hx0_mem 0 0 i j).2.2.2.1, abs_nonneg (dxμf x μ₀ 0 i j)]
  have hint_entry : ∀ H : E(d) → P₂(d) → E(d) → M(d),
      Continuous (fun p : E(d) × P₂(d) × E(d) ↦ H p.1 p.2.1 p.2.2) →
      (∀ y, |H x μ₀ y i j| ≤ C) → Integrable (fun ω ↦ H x μ₀ (θ₀ ω) i j) P := fun H hH hb ↦
    (integrable_const (C + 1)).mono'
      ((continuous_apply j |>.comp (continuous_apply i |>.comp hH)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk
          (aestronglyMeasurable_const.prodMk (Lp.aestronglyMeasurable θ₀))))
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; linarith [hb (θ₀ ω)])
  refine ae_eq_of_forall_measurableSet_integral_eq
    (hint_entry dxμf hcont_dxμ fun y ↦ (hC (x, μ₀) hx0_mem y 0 i j).2.2.2.1)
    (hint_entry dμxf hcont_dμx fun y ↦ (hC (x, μ₀) hx0_mem y 0 i j).2.2.2.2.1) fun A hA ↦ ?_
  set ej : E(d) := EuclideanSpace.single j 1
  set ei : E(d) := EuclideanSpace.single i 1
  set ξ_fn : Ω → E(d) := A.indicator fun _ ↦ ei
  have hmemξ : MemLp ξ_fn 2 P :=
    memLp_indicator_const 2 hA.nullMeasurableSet ei (Or.inr (measure_ne_top P A))
  set ξ : Lp (E(d)) 2 P := hmemξ.toLp ξ_fn
  have hξ_norm : ‖ξ‖ ≤ 1 := by
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    rw [Lp.norm_toLp]
    have hb : eLpNorm ξ_fn 2 P ≤ P Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 := by
      refine eLpNorm_le_of_ae_bound hmemξ.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [ξ_fn, hω, hei_norm]
    simp only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one] at hb
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hb).trans_eq ENNReal.toReal_one
  set δ := min (rx / 2) (rμ / 2)
  have hδ : 0 < δ := lt_min (half_pos hrx) (half_pos hrμ)
  have hmemU : ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
      (x + s • ej, wassersteinLawOfLp P (θ₀ + t • ξ)) ∈ U := fun s t hs ht ↦ by
    refine hsubU ⟨hballx ?_, hballμ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hej : ‖ej‖ = 1 := by simp [ej]
      rw [hej, mul_one]; exact hs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrx))
    · rw [Metric.mem_ball]
      have hlip := (lipschitzWith_wassersteinLawOfLp P).dist_le_mul (θ₀ + t • ξ) θ₀
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs] at hlip
      calc dist (wassersteinLawOfLp P (θ₀ + t • ξ)) μ₀ ≤ |t| * ‖ξ‖ := hlip
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hξ_norm (abs_nonneg t)
        _ < rμ := by linarith [(min_le_right (rx / 2) (rμ / 2)).trans_lt (half_lt_self hrμ)]
  let F₁ : ℝ → ℝ → ℝ := fun s t ↦
    ∫ ω in A, dxμf (x + s • ej) (wassersteinLawOfLp P (θ₀ + t • ξ)) (θ₀ ω + t • ξ_fn ω) i j ∂P
  let F₂ : ℝ → ℝ → ℝ := fun s t ↦
    ∫ ω in A, dμxf (x + s • ej) (wassersteinLawOfLp P (θ₀ + t • ξ)) (θ₀ ω + t • ξ_fn ω) i j ∂P
  have hcont_F : ∀ H : E(d) → P₂(d) → E(d) → M(d),
      Continuous (fun p : E(d) × P₂(d) × E(d) ↦ H p.1 p.2.1 p.2.2) →
      (∀ p ∈ U, ∀ y, |H p.1 p.2 y i j| ≤ C) →
      ContinuousOn (Function.uncurry fun s t ↦
        ∫ ω in A, H (x + s • ej) (wassersteinLawOfLp P (θ₀ + t • ξ)) (θ₀ ω + t • ξ_fn ω) i j ∂P)
        (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) := by
    intro H hH hHbdd p₀ _
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun _ ↦ C + 1) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with p _
      have hm_y := (Lp.aestronglyMeasurable θ₀).add (hmemξ.aestronglyMeasurable.const_smul p.2)
      exact ((continuous_apply j |>.comp (continuous_apply i |>.comp hH)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk (aestronglyMeasurable_const.prodMk hm_y))).restrict
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hUp := hmemU p.1 p.2 (abs_le.2 hp.1) (abs_le.2 hp.2)
      exact .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; linarith [hHbdd _ hUp (θ₀ ω + p.2 • ξ_fn ω)]
    · refine .of_forall fun ω ↦ Continuous.continuousWithinAt ?_
      exact continuous_apply j |>.comp (continuous_apply i |>.comp (hH.comp
        ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
          (((continuous_wassersteinLawOfLp P).comp
            (continuous_const.add (continuous_snd.smul continuous_const))).prodMk
            (continuous_const.add (continuous_snd.smul continuous_const))))))
  have hcF₁ := hcont_F dxμf hcont_dxμ fun p hp y ↦ (hC p hp y 0 i j).2.2.2.1
  have hcF₂ := hcont_F dμxf hcont_dμx fun p hp y ↦ (hC p hp y 0 i j).2.2.2.2.1
  have hF0 : F₁ 0 0 = F₂ 0 0 := by
    refine eq_of_double_integral_eq hδ hcF₁ hcF₂ 1 (by norm_num) fun a ha ↦ ?_
    simp only [one_mul]
    set rect := f (x + a • ej) (wassersteinLawOfLp P (θ₀ + a • ξ)) -
      f x (wassersteinLawOfLp P (θ₀ + a • ξ)) -
      (f (x + a • ej) (wassersteinLawOfLp P θ₀) - f x (wassersteinLawOfLp P θ₀))
    have hsub_δ : Set.uIcc 0 a ⊆ Set.Icc (-δ) δ := by
      rw [Set.uIcc_of_le ha.1.le]; exact fun u hu ↦ ⟨by linarith [hu.1], hu.2.trans ha.2.le⟩
    have h_rhs : ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, F₂ s t = rect := by
      have hinner2 : ∀ s ∈ Set.uIcc 0 a, ∫ t in (0 : ℝ)..a, F₂ s t =
          dxf (x + s • ej) (wassersteinLawOfLp P (θ₀ + a • ξ)) j -
            dxf (x + s • ej) (wassersteinLawOfLp P θ₀) j := by
        intro s hs
        have hderiv_t : ∀ t : ℝ,
            HasDerivAt (fun ε : ℝ ↦ dxf (x + s • ej) (wassersteinLawOfLp P (θ₀ + ε • ξ)) j)
              (F₂ s t) t := fun t ↦ by
          have hd := ((hdxf_c11 j).2.1 (x + s • ej)).2.2.hasDerivAt_add_smul θ₀ ξ t
          have hval : ∫ ω, ⟪(WithLp.toLp 2 fun k ↦
              dμxf (x + s • ej) (wassersteinLawOfLp P (θ₀ + t • ξ)) ((θ₀ + t • ξ) ω) k j),
              ξ ω⟫ ∂P = F₂ s t := by
            have hae : ∀ᵐ ω ∂P, (θ₀ + t • ξ) ω = θ₀ ω + t • ξ_fn ω ∧ ξ ω = ξ_fn ω := by
              filter_upwards [Lp.coeFn_add θ₀ (t • ξ), Lp.coeFn_smul t ξ, hmemξ.coeFn_toLp]
                with ω h1 h2 h3
              exact ⟨by rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3], h3⟩
            change _ = ∫ ω in A, _ ∂P
            rw [← integral_indicator hA]
            refine integral_congr_ae (hae.mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
            dsimp only; rw [hω1, hω2]
            by_cases hωA : ω ∈ A <;> simp [ξ_fn, ei, hωA, PiLp.inner_apply]
          rw [hval] at hd
          simpa [wassersteinLift_apply] using hd
        have hcont_t : ContinuousOn (F₂ s) (Set.uIcc 0 a) :=
          hcF₂.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hsub_δ hs, hsub_δ ht⟩
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hderiv_t t) hcont_t.intervalIntegrable
      rw [intervalIntegral.integral_congr hinner2]
      have hderiv_s : ∀ μ : P₂(d), ∀ s : ℝ,
          HasDerivAt (fun r : ℝ ↦ f (x + r • ej) μ) (dxf (x + s • ej) μ j) s := fun μ s ↦ by
        have hline : HasDerivAt (fun r : ℝ ↦ x + r • ej) ej s := by
          simpa using ((hasDerivAt_id s).smul_const ej).const_add x
        have hcomp : HasDerivAt (fun r : ℝ ↦ f (x + r • ej) μ)
            (innerSL ℝ (dxf (x + s • ej) μ) ej) s := by
          simpa [Function.comp_def] using (hc11.2.2.1 (x + s • ej) μ).comp_hasDerivAt s hline
        have heq_in : innerSL ℝ (dxf (x + s • ej) μ) ej = dxf (x + s • ej) μ j := by
          rw [innerSL_apply_apply, PiLp.inner_apply]; simp [ej]
        rwa [heq_in] at hcomp
      have hcont_s : ∀ μ : P₂(d), Continuous (fun s : ℝ ↦ dxf (x + s • ej) μ j) := fun μ ↦
        continuous_coord j (hc11.2.2.2.1.comp
          ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const))
      rw [intervalIntegral.integral_sub
        (hcont_s _).continuousOn.intervalIntegrable (hcont_s _).continuousOn.intervalIntegrable,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_s _ s)
          (hcont_s _).continuousOn.intervalIntegrable,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_s _ s)
          (hcont_s _).continuousOn.intervalIntegrable]
      simp [rect]
    have h_lhs : ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..a, F₁ s t = rect := by
      have hint_on : IntegrableOn (Function.uncurry F₁) (Set.uIoc 0 a ×ˢ Set.uIoc 0 a) :=
        ((hcF₁.mono (Set.prod_mono hsub_δ hsub_δ)).integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      rw [intervalIntegral_intervalIntegral_swap hint_on]
      have hinner1 : ∀ t ∈ Set.uIcc 0 a, ∫ s in (0 : ℝ)..a, F₁ s t =
          ∫ ω, ⟪dμf (x + a • ej) (wassersteinLawOfLp P (θ₀ + t • ξ)) ((θ₀ + t • ξ) ω) -
            dμf x (wassersteinLawOfLp P (θ₀ + t • ξ)) ((θ₀ + t • ξ) ω), ξ ω⟫ ∂P := by
        intro t ht
        set μt := wassersteinLawOfLp P (θ₀ + t • ξ)
        have hae_uIoc : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.uIoc 0 a)).prod P),
            p.1 ∈ Set.uIoc 0 a :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (ae_restrict_mem measurableSet_uIoc)
        have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun s ω ↦
            dxμf (x + s • ej) μt (θ₀ ω + t • ξ_fn ω) i j)
            ((volume.restrict (Set.uIoc 0 a)).prod P) := by
          have hmy := ((Lp.aestronglyMeasurable θ₀).add
            (hmemξ.aestronglyMeasurable.const_smul t)).comp_snd
            (μ := volume.restrict (Set.uIoc 0 a))
          have hmx : AEStronglyMeasurable (fun p : ℝ × Ω ↦ x + p.1 • ej)
              ((volume.restrict (Set.uIoc 0 a)).prod P) :=
            ((continuous_const.add ((continuous_id (X := ℝ)).smul
              continuous_const)).aestronglyMeasurable
              (μ := volume.restrict (Set.uIoc 0 a))).comp_fst (ν := P)
          exact (continuous_apply j |>.comp
            (continuous_apply i |>.comp hcont_dxμ)).comp_aestronglyMeasurable
            (hmx.prodMk (aestronglyMeasurable_const.prodMk hmy))
        have hbdd_prod : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.uIoc 0 a)).prod P),
            |dxμf (x + p.1 • ej) μt (θ₀ p.2 + t • ξ_fn p.2) i j| ≤ C + 1 :=
          hae_uIoc.mono fun p hp1 ↦ by
            have hUpt := hmemU p.1 t (abs_le.2 (hsub_δ (Set.uIoc_subset_uIcc hp1)))
              (abs_le.2 (hsub_δ ht))
            linarith [(hC _ hUpt (θ₀ p.2 + t • ξ_fn p.2) 0 i j).2.2.2.1]
        change ∫ s in (0 : ℝ)..a,
          (∫ ω in A, dxμf (x + s • ej) μt (θ₀ ω + t • ξ_fn ω) i j ∂P) = _
        rw [intervalIntegral_indicator_swap hC0 hA hmeas_prod hbdd_prod]
        have hae_θ : ∀ᵐ ω ∂P, (θ₀ + t • ξ) ω = θ₀ ω + t • ξ_fn ω ∧ ξ ω = ξ_fn ω := by
          filter_upwards [Lp.coeFn_add θ₀ (t • ξ), Lp.coeFn_smul t ξ, hmemξ.coeFn_toLp]
            with ω h1 h2 h3
          exact ⟨by rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3], h3⟩
        refine integral_congr_ae (hae_θ.mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
        dsimp only; rw [hω1, hω2]
        by_cases hωA : ω ∈ A
        · simp only [Set.indicator_of_mem hωA, ξ_fn, ei, PiLp.inner_apply, PiLp.sub_apply]
          have hderiv_s : ∀ s : ℝ,
              HasDerivAt (fun r : ℝ ↦ dμf (x + r • ej) μt (θ₀ ω + t • ei) i)
                (dxμf (x + s • ej) μt (θ₀ ω + t • ei) i j) s := fun s ↦ by
            have hline : HasDerivAt (fun r : ℝ ↦ x + r • ej) ej s := by
              simpa using ((hasDerivAt_id s).smul_const ej).const_add x
            have hcomp : HasDerivAt (fun r : ℝ ↦ dμf (x + r • ej) μt (θ₀ ω + t • ei) i)
                (innerSL ℝ (WithLp.toLp 2 fun k ↦ dxμf (x + s • ej) μt (θ₀ ω + t • ei) i k) ej)
                s := by
              simpa [Function.comp_def] using
                ((hdμf_c11 i (θ₀ ω + t • ei)).2.2.1 (x + s • ej) μt).comp_hasDerivAt s hline
            have heq_in :
                innerSL ℝ (WithLp.toLp 2 fun k ↦ dxμf (x + s • ej) μt (θ₀ ω + t • ei) i k) ej =
                  dxμf (x + s • ej) μt (θ₀ ω + t • ei) i j := by
              rw [innerSL_apply_apply, PiLp.inner_apply]; simp [ej]
            rwa [heq_in] at hcomp
          have hcont_s : Continuous (fun s : ℝ ↦ dxμf (x + s • ej) μt (θ₀ ω + t • ei) i j) :=
            continuous_apply j |>.comp (continuous_apply i |>.comp
              (hcont_dxμ.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
                (continuous_const.prodMk continuous_const))))
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_s s)
            hcont_s.continuousOn.intervalIntegrable]
          simp [ei, PiLp.single_apply]
        · simp [hωA, ξ_fn]
      rw [intervalIntegral.integral_congr hinner1]
      have hG_lions : HasLionsDerivOnSpace P (fun μ ↦ f (x + a • ej) μ - f x μ)
          (fun μ y ↦ dμf (x + a • ej) μ y - dμf x μ y) :=
        (hc11.2.1 (x + a • ej)).2.2.sub (hc11.2.1 x).2.2
      have hG_cont := (continuousOn_slice_right hcF₁ hsub_δ hsub_δ).congr (Set.EqOn.symm hinner1)
      simpa [rect, wassersteinLift_apply] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hG_lions.hasDerivAt_add_smul θ₀ ξ t) hG_cont.intervalIntegrable
    rw [h_lhs, h_rhs]
  simpa [F₁, F₂, μ₀] using hF0

/-- One-dimensional scalar specialization of `lions_commute_x_mu_ae` (`d = 1`). -/
theorem lions_commute_x_mu_ae_dim1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {f : E(1) → P₂(1) → ℝ} {dxf : E(1) → P₂(1) → E(1)} {dμf : E(1) → P₂(1) → E(1) → E(1)}
    {dxxf : E(1) → P₂(1) → M(1)} {dxμf dμxf dyμf : E(1) → P₂(1) → E(1) → M(1)}
    {dμμf : E(1) → P₂(1) → E(1) → E(1) → M(1)}
    (hf : IsLionsMixedC22LocOn P f dxf dμf dxxf dxμf dμxf dyμf dμμf)
    (x : E(1)) (θ₀ : Lp (E(1)) 2 P) :
    (fun ω ↦ dxμf x (wassersteinLawOfLp P θ₀) (θ₀ ω) 0 0) =ᵐ[P]
      (fun ω ↦ dμxf x (wassersteinLawOfLp P θ₀) (θ₀ ω) 0 0) :=
  (lions_commute_x_mu_ae hf x θ₀).mono fun _ hω ↦ congrFun (congrFun hω 0) 0

/-- **Commutativity of time and Lions measure derivatives**: for `0 < T`, `t ∈ [0, T]`, and
`f ∈ C^{1,2}_{b,loc}([0, T] × P₂(ℝᵈ))` whose mixed derivatives `∂_t ∂_μ f` and `∂_μ ∂_t f`
exist, are continuous on `[0, T] × P₂(ℝᵈ) × ℝᵈ`, and are bounded, we have
`∂_t ∂_μ f(t, law θ₀; θ₀) = ∂_μ ∂_t f(t, law θ₀; θ₀)` `P`-almost everywhere. -/
theorem lions_commute_t_mu_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f dtf : ℝ → P₂(d) → ℝ} {dμf dtμf dμtf : ℝ → P₂(d) → E(d) → E(d)}
    {dxμf : ℝ → P₂(d) → E(d) → M(d)} {dμμf : ℝ → P₂(d) → E(d) → E(d) → M(d)}
    (hf : IsLionsTimeC12LocOn P T f dtf dμf dxμf dμμf)
    (hdtμ : ∀ (i : Fin d) (μ : P₂(d)) (y : E(d)), ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ dμf r μ y i) (dtμf s μ y i) (Set.Icc 0 T) s)
    (hdμt : ∀ s ∈ Set.Icc 0 T, HasLionsDerivOnSpace P (dtf s) (dμtf s))
    (hcont_dtμ : ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dtμf p.1 p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hcont_dμt : ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ dμtf p.1 p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hbdd : ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ μ y, ‖dtμf s μ y‖ ≤ M ∧ ‖dμtf s μ y‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (θ₀ : Lp (E(d)) 2 P) :
    (fun ω ↦ dtμf t (wassersteinLawOfLp P θ₀) (θ₀ ω)) =ᵐ[P]
      (fun ω ↦ dμtf t (wassersteinLawOfLp P θ₀) (θ₀ ω)) := by
  rcases hf with ⟨⟨_, hfc2, hf_t, hcont_dtf, _, _, _⟩, _⟩
  obtain ⟨M, hM⟩ := hbdd
  refine vector_ae_eq_of_coord fun i ↦ ?_
  set μ₀ := wassersteinLawOfLp P θ₀
  have hM0 : 0 ≤ M + 1 := by linarith [(hM t ht μ₀ 0).1, norm_nonneg (dtμf t μ₀ 0)]
  have hint_vec : ∀ H : ℝ → P₂(d) → E(d) → E(d),
      ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ H p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ y, ‖H t μ₀ y‖ ≤ M) → Integrable (fun ω ↦ H t μ₀ (θ₀ ω) i) P := fun H hH hb ↦
    (integrable_const (M + 1)).mono'
      ((continuous_coord i (hH.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        fun _ ↦ ⟨ht, trivial⟩)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ₀))
      (.of_forall fun ω ↦ by linarith [(PiLp.norm_apply_le (H t μ₀ (θ₀ ω)) i).trans (hb (θ₀ ω))])
  refine ae_eq_of_forall_measurableSet_integral_eq
    (hint_vec dtμf hcont_dtμ fun y ↦ (hM t ht μ₀ y).1)
    (hint_vec dμtf hcont_dμt fun y ↦ (hM t ht μ₀ y).2) fun A hA ↦ ?_
  set ei : E(d) := EuclideanSpace.single i 1
  set ξ_fn : Ω → E(d) := A.indicator fun _ ↦ ei
  have hmemξ : MemLp ξ_fn 2 P :=
    memLp_indicator_const 2 hA.nullMeasurableSet ei (Or.inr (measure_ne_top P A))
  set ξ : Lp (E(d)) 2 P := hmemξ.toLp ξ_fn
  set σ : ℝ := if t ≤ T / 2 then 1 else -1
  have hσ_abs : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hδ : 0 < T / 2 := half_pos hT
  have ht_mem : ∀ s : ℝ, s ∈ Set.uIcc 0 (σ * (T / 2)) → t + s ∈ Set.Icc 0 T := fun s hs ↦ by
    simp only [σ] at hs
    split_ifs at hs with hhalf
    · rw [one_mul, Set.uIcc_of_le hδ.le] at hs
      exact ⟨by linarith [ht.1, hs.1], by linarith [hhalf, hs.2]⟩
    · push Not at hhalf
      rw [neg_one_mul, Set.uIcc_of_ge (by linarith : -(T / 2) ≤ 0)] at hs
      exact ⟨by linarith [hhalf, hs.1], by linarith [ht.2, hs.2]⟩
  set clampT : ℝ → ℝ := fun s ↦ max 0 (min T (t + s))
  have hclamp_mem : ∀ s : ℝ, clampT s ∈ Set.Icc 0 T := fun s ↦
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ a ∈ Set.Ioo 0 (T / 2), ∀ s ∈ Set.uIcc 0 (σ * a), clampT s = t + s := by
    intro a ha s hs
    have hs' : s ∈ Set.uIcc 0 (σ * (T / 2)) := by
      simp only [σ] at hs ⊢
      split_ifs at hs ⊢
      · rw [one_mul, Set.uIcc_of_le ha.1.le] at hs
        rw [one_mul, Set.uIcc_of_le hδ.le]; exact ⟨hs.1, hs.2.trans ha.2.le⟩
      · rw [neg_one_mul, Set.uIcc_of_ge (by linarith [ha.1] : -a ≤ 0)] at hs
        rw [neg_one_mul, Set.uIcc_of_ge (by linarith : -(T / 2) ≤ 0)]
        exact ⟨by linarith [hs.1, ha.2], hs.2⟩
    have hts := ht_mem s hs'
    simp [clampT, min_eq_right hts.2, max_eq_right hts.1]
  have hcont_clamp : Continuous clampT :=
    continuous_const.max (continuous_const.min (continuous_const.add continuous_id))
  let F₁ : ℝ → ℝ → ℝ := fun s r ↦
    ∫ ω in A, dtμf (clampT s) (wassersteinLawOfLp P (θ₀ + r • ξ)) (θ₀ ω + r • ξ_fn ω) i ∂P
  let F₂ : ℝ → ℝ → ℝ := fun s r ↦
    ∫ ω in A, dμtf (clampT s) (wassersteinLawOfLp P (θ₀ + r • ξ)) (θ₀ ω + r • ξ_fn ω) i ∂P
  have hcont_F : ∀ H : ℝ → P₂(d) → E(d) → E(d),
      ContinuousOn (fun p : ℝ × P₂(d) × E(d) ↦ H p.1 p.2.1 p.2.2) (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ s ∈ Set.Icc 0 T, ∀ μ y, ‖H s μ y‖ ≤ M) →
      ContinuousOn (Function.uncurry fun s r ↦
        ∫ ω in A, H (clampT s) (wassersteinLawOfLp P (θ₀ + r • ξ)) (θ₀ ω + r • ξ_fn ω) i ∂P)
        (Set.Icc (-(T / 2)) (T / 2) ×ˢ Set.Icc (-(T / 2)) (T / 2)) := by
    intro H hH hHbdd p₀ _
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun _ ↦ M + 1) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with p _
      have hc_slice : Continuous (fun y : E(d) ↦
          H (clampT p.1) (wassersteinLawOfLp P (θ₀ + p.2 • ξ)) y i) :=
        continuous_coord i (hH.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun _ ↦ ⟨hclamp_mem p.1, trivial⟩)
      have hm_y := (Lp.aestronglyMeasurable θ₀).add (hmemξ.aestronglyMeasurable.const_smul p.2)
      exact (hc_slice.comp_aestronglyMeasurable hm_y).restrict
    · filter_upwards [self_mem_nhdsWithin] with p _
      exact .of_forall fun ω ↦ by
        set v := H (clampT p.1) (wassersteinLawOfLp P (θ₀ + p.2 • ξ)) (θ₀ ω + p.2 • ξ_fn ω)
        linarith [(PiLp.norm_apply_le v i).trans
          (hHbdd (clampT p.1) (hclamp_mem p.1) (wassersteinLawOfLp P (θ₀ + p.2 • ξ))
            (θ₀ ω + p.2 • ξ_fn ω))]
    · refine .of_forall fun ω ↦ Continuous.continuousWithinAt ?_
      exact continuous_coord i (hH.comp_continuous
        ((hcont_clamp.comp continuous_fst).prodMk
          (((continuous_wassersteinLawOfLp P).comp
            (continuous_const.add (continuous_snd.smul continuous_const))).prodMk
            (continuous_const.add (continuous_snd.smul continuous_const))))
        fun p ↦ ⟨hclamp_mem p.1, trivial⟩)
  have hcF₁ := hcont_F dtμf hcont_dtμ fun s hs μ y ↦ (hM s hs μ y).1
  have hcF₂ := hcont_F dμtf hcont_dμt fun s hs μ y ↦ (hM s hs μ y).2
  have hftc_Icc : ∀ (g g' : ℝ → ℝ) (a : ℝ), a ∈ Set.Ioo 0 (T / 2) →
      (∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt g (g' τ) (Set.Icc 0 T) τ) →
      ContinuousOn g' (Set.Icc 0 T) →
      ∫ s in (0 : ℝ)..(σ * a), g' (clampT s) = g (t + σ * a) - g t := by
    intro g g' a ha hg_deriv hg'_cont
    rw [intervalIntegral.integral_congr fun s hs ↦ by rw [hclamp_eq a ha s hs]]
    have hsub_uIcc : ∀ s ∈ Set.uIcc 0 (σ * a), t + s ∈ Set.Icc 0 T := fun s hs ↦ by
      rw [← hclamp_eq a ha s hs]; exact hclamp_mem s
    have hg_cont : ContinuousOn (fun s ↦ g (t + s)) (Set.uIcc 0 (σ * a)) :=
      (HasDerivWithinAt.continuousOn hg_deriv).comp (continuousOn_const.add continuousOn_id)
        hsub_uIcc
    have hg'_int : IntervalIntegrable (fun s ↦ g' (t + s)) volume 0 (σ * a) :=
      (hg'_cont.comp (continuousOn_const.add continuousOn_id) hsub_uIcc).intervalIntegrable
    have hright : ∀ s ∈ Set.Ioo (min 0 (σ * a)) (max 0 (σ * a)),
        HasDerivWithinAt (fun r ↦ g (t + r)) (g' (t + s)) (Set.Ioi s) s := fun s hs ↦ by
      have hts_Ioo : t + s ∈ Set.Ioo 0 T := by
        simp only [σ] at hs
        split_ifs at hs with hhalf
        · rw [one_mul, min_eq_left ha.1.le, max_eq_right ha.1.le] at hs
          exact ⟨by linarith [ht.1, hs.1], by linarith [hhalf, hs.2, ha.2]⟩
        · push Not at hhalf
          rw [neg_one_mul, min_eq_right (by linarith [ha.1] : -a ≤ 0),
            max_eq_left (by linarith [ha.1] : -a ≤ 0)] at hs
          exact ⟨by linarith [hhalf, hs.1, ha.2], by linarith [ht.2, hs.2]⟩
      have hd_at : HasDerivAt g (g' (t + s)) (t + s) :=
        (hg_deriv (t + s) (Set.Ioo_subset_Icc_self hts_Ioo)).hasDerivAt
          (Icc_mem_nhds hts_Ioo.1 hts_Ioo.2)
      have hadd : HasDerivAt (fun r : ℝ ↦ t + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t
      have hcomp : HasDerivAt (fun r : ℝ ↦ g (t + r)) (g' (t + s) * 1) s := hd_at.comp s hadd
      rw [mul_one] at hcomp; exact hcomp.hasDerivWithinAt
    simpa using intervalIntegral.integral_eq_sub_of_hasDeriv_right hg_cont hright hg'_int
  have hF0 : F₁ 0 0 = F₂ 0 0 := by
    refine eq_of_double_integral_eq hδ hcF₁ hcF₂ σ hσ_abs fun a ha ↦ ?_
    set rect := f (t + σ * a) (wassersteinLawOfLp P (θ₀ + a • ξ)) -
      f t (wassersteinLawOfLp P (θ₀ + a • ξ)) -
      (f (t + σ * a) (wassersteinLawOfLp P θ₀) - f t (wassersteinLawOfLp P θ₀))
    have hsub_s : Set.uIcc 0 (σ * a) ⊆ Set.Icc (-(T / 2)) (T / 2) := fun s hs ↦
      abs_le.1 ((abs_le_of_mem_uIcc_zero_mul hσ_abs ha.1.le hs).trans ha.2.le)
    have hsub_r : Set.uIcc 0 a ⊆ Set.Icc (-(T / 2)) (T / 2) := by
      rw [Set.uIcc_of_le ha.1.le]; exact fun r hr ↦ ⟨by linarith [hr.1, hδ], hr.2.trans ha.2.le⟩
    have h_rhs : ∫ s in (0 : ℝ)..(σ * a), ∫ r in (0 : ℝ)..a, F₂ s r = rect := by
      have hinner2 : ∀ s ∈ Set.uIcc 0 (σ * a), ∫ r in (0 : ℝ)..a, F₂ s r =
          dtf (clampT s) (wassersteinLawOfLp P (θ₀ + a • ξ)) -
            dtf (clampT s) (wassersteinLawOfLp P θ₀) := by
        intro s hs
        have hderiv_r : ∀ r : ℝ,
            HasDerivAt (fun ε : ℝ ↦ dtf (clampT s) (wassersteinLawOfLp P (θ₀ + ε • ξ)))
              (F₂ s r) r := fun r ↦ by
          have hd := (hdμt (clampT s) (hclamp_mem s)).hasDerivAt_add_smul θ₀ ξ r
          have hval : ∫ ω, ⟪dμtf (clampT s) (wassersteinLawOfLp P (θ₀ + r • ξ)) ((θ₀ + r • ξ) ω),
              ξ ω⟫ ∂P = F₂ s r := by
            have hae : ∀ᵐ ω ∂P, (θ₀ + r • ξ) ω = θ₀ ω + r • ξ_fn ω ∧ ξ ω = ξ_fn ω := by
              filter_upwards [Lp.coeFn_add θ₀ (r • ξ), Lp.coeFn_smul r ξ, hmemξ.coeFn_toLp]
                with ω h1 h2 h3
              exact ⟨by rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3], h3⟩
            change _ = ∫ ω in A, _ ∂P
            rw [← integral_indicator hA]
            refine integral_congr_ae (hae.mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
            dsimp only; rw [hω1, hω2]
            by_cases hωA : ω ∈ A <;> simp [ξ_fn, ei, hωA, PiLp.inner_apply]
          rw [hval] at hd
          simpa [wassersteinLift_apply] using hd
        have hcont_r : ContinuousOn (F₂ s) (Set.uIcc 0 a) :=
          hcF₂.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hsub_s hs, hsub_r hr⟩
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ hderiv_r r) hcont_r.intervalIntegrable
      rw [intervalIntegral.integral_congr hinner2]
      have hc_dtf : ∀ μ : P₂(d), ContinuousOn (fun τ ↦ dtf τ μ) (Set.Icc 0 T) := fun μ ↦
        hcont_dtf.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, trivial⟩
      have hc_clamp : ∀ μ : P₂(d), Continuous (fun s ↦ dtf (clampT s) μ) := fun μ ↦
        (hc_dtf μ).comp_continuous hcont_clamp hclamp_mem
      rw [intervalIntegral.integral_sub
        (hc_clamp _).continuousOn.intervalIntegrable (hc_clamp _).continuousOn.intervalIntegrable,
        hftc_Icc _ _ a ha (hf_t _) (hc_dtf _),
        hftc_Icc _ _ a ha (hf_t _) (hc_dtf _)]
    have h_lhs : ∫ s in (0 : ℝ)..(σ * a), ∫ r in (0 : ℝ)..a, F₁ s r = rect := by
      have hint_on : IntegrableOn (Function.uncurry F₁)
          (Set.uIoc 0 (σ * a) ×ˢ Set.uIoc 0 a) :=
        ((hcF₁.mono (Set.prod_mono hsub_s hsub_r)).integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      rw [intervalIntegral_intervalIntegral_swap hint_on]
      have hts_end : t + σ * a ∈ Set.Icc 0 T :=
        hclamp_eq a ha (σ * a) Set.right_mem_uIcc ▸ hclamp_mem (σ * a)
      have hinner1 : ∀ r ∈ Set.uIcc 0 a, ∫ s in (0 : ℝ)..(σ * a), F₁ s r =
          ∫ ω, ⟪dμf (t + σ * a) (wassersteinLawOfLp P (θ₀ + r • ξ)) ((θ₀ + r • ξ) ω) -
            dμf t (wassersteinLawOfLp P (θ₀ + r • ξ)) ((θ₀ + r • ξ) ω), ξ ω⟫ ∂P := by
        intro r _
        set μr := wassersteinLawOfLp P (θ₀ + r • ξ)
        have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun s ω ↦
            dtμf (clampT s) μr (θ₀ ω + r • ξ_fn ω) i)
            ((volume.restrict (Set.uIoc 0 (σ * a))).prod P) := by
          have hc_comp : Continuous (fun q : ℝ × E(d) ↦ dtμf (clampT q.1) μr q.2 i) :=
            continuous_coord i (hcont_dtμ.comp_continuous
              ((hcont_clamp.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
              fun q ↦ ⟨hclamp_mem q.1, trivial⟩)
          have hms := (measurable_id.aestronglyMeasurable
            (μ := volume.restrict (Set.uIoc 0 (σ * a)))).comp_fst (ν := P)
          have hmy := ((Lp.aestronglyMeasurable θ₀).add
            (hmemξ.aestronglyMeasurable.const_smul r)).comp_snd
            (μ := volume.restrict (Set.uIoc 0 (σ * a)))
          exact hc_comp.comp_aestronglyMeasurable (hms.prodMk hmy)
        have hbdd_prod : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.uIoc 0 (σ * a))).prod P),
            |dtμf (clampT p.1) μr (θ₀ p.2 + r • ξ_fn p.2) i| ≤ M + 1 :=
          .of_forall fun p ↦ by
            set v := dtμf (clampT p.1) μr (θ₀ p.2 + r • ξ_fn p.2)
            rw [← Real.norm_eq_abs]
            linarith [(PiLp.norm_apply_le v i).trans
              (hM (clampT p.1) (hclamp_mem p.1) μr (θ₀ p.2 + r • ξ_fn p.2)).1]
        change ∫ s in (0 : ℝ)..(σ * a),
          (∫ ω in A, dtμf (clampT s) μr (θ₀ ω + r • ξ_fn ω) i ∂P) = _
        rw [intervalIntegral_indicator_swap hM0 hA hmeas_prod hbdd_prod]
        have hae_θ : ∀ᵐ ω ∂P, (θ₀ + r • ξ) ω = θ₀ ω + r • ξ_fn ω ∧ ξ ω = ξ_fn ω := by
          filter_upwards [Lp.coeFn_add θ₀ (r • ξ), Lp.coeFn_smul r ξ, hmemξ.coeFn_toLp]
            with ω h1 h2 h3
          exact ⟨by rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3], h3⟩
        refine integral_congr_ae (hae_θ.mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
        dsimp only; rw [hω1, hω2]
        by_cases hωA : ω ∈ A
        · simp only [Set.indicator_of_mem hωA, ξ_fn, ei, PiLp.inner_apply, PiLp.sub_apply]
          have hc_dtμ : ContinuousOn (fun τ ↦ dtμf τ μr (θ₀ ω + r • ei) i) (Set.Icc 0 T) :=
            continuousOn_coord i (hcont_dtμ.comp
              (continuousOn_id.prodMk (continuousOn_const (c := (μr, θ₀ ω + r • ei))))
              fun τ hτ ↦ ⟨hτ, trivial⟩)
          rw [hftc_Icc _ _ a ha (hdtμ i μr (θ₀ ω + r • ei)) hc_dtμ]
          simp [ei, PiLp.single_apply]
        · simp [hωA, ξ_fn]
      rw [intervalIntegral.integral_congr hinner1]
      have hG_lions : HasLionsDerivOnSpace P (fun μ ↦ f (t + σ * a) μ - f t μ)
          (fun μ y ↦ dμf (t + σ * a) μ y - dμf t μ y) :=
        (hfc2 (t + σ * a) hts_end).1.2.2.sub (hfc2 t ht).1.2.2
      have hG_cont := (continuousOn_slice_right hcF₁ hsub_s hsub_r).congr (Set.EqOn.symm hinner1)
      simpa [rect, wassersteinLift_apply] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hG_lions.hasDerivAt_add_smul θ₀ ξ r) hG_cont.intervalIntegrable
    rw [h_lhs, h_rhs]
  have hclamp0 : clampT 0 = t := by simp [clampT, min_eq_right ht.2, max_eq_right ht.1]
  simpa [F₁, F₂, μ₀, hclamp0] using hF0

/-- One-dimensional scalar specialization of `lions_commute_t_mu_ae` (`d = 1`). -/
theorem lions_commute_t_mu_ae_dim1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T)
    {f dtf : ℝ → P₂(1) → ℝ} {dμf dtμf dμtf : ℝ → P₂(1) → E(1) → E(1)}
    {dxμf : ℝ → P₂(1) → E(1) → M(1)} {dμμf : ℝ → P₂(1) → E(1) → E(1) → M(1)}
    (hf : IsLionsTimeC12LocOn P T f dtf dμf dxμf dμμf)
    (hdtμ : ∀ (i : Fin 1) (μ : P₂(1)) (y : E(1)), ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ dμf r μ y i) (dtμf s μ y i) (Set.Icc 0 T) s)
    (hdμt : ∀ s ∈ Set.Icc 0 T, HasLionsDerivOnSpace P (dtf s) (dμtf s))
    (hcont_dtμ : ContinuousOn (fun p : ℝ × P₂(1) × E(1) ↦ dtμf p.1 p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hcont_dμt : ContinuousOn (fun p : ℝ × P₂(1) × E(1) ↦ dμtf p.1 p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hbdd : ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ μ y, ‖dtμf s μ y‖ ≤ M ∧ ‖dμtf s μ y‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (θ₀ : Lp (E(1)) 2 P) :
    (fun ω ↦ dtμf t (wassersteinLawOfLp P θ₀) (θ₀ ω) 0) =ᵐ[P]
      (fun ω ↦ dμtf t (wassersteinLawOfLp P θ₀) (θ₀ ω) 0) :=
  (lions_commute_t_mu_ae hT hf hdtμ hdμt hcont_dtμ hcont_dμt hbdd ht θ₀).mono
    fun _ hω ↦ congrArg (fun v : E(1) ↦ v 0) hω

end Commutativity

end PaperLib.ProbabilityTheory
