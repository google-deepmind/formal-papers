module

public import PaperLib.Probability.Diffusion.AffineResolvent.Resolvent
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Process.HittingTime

import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import PaperLib.Probability.MarkovProcess.PathLawFamily
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.HittingTime.Countable

/-!
# Killed Affine Diffusions and the Resolvent-Killing Identity

This module defines the pathwise affine-coefficient diffusion `affineDiffusionPath` solving the
exponentially modulated SDE $dY_t = (a Y_t + c)\,dt + \sigma Y_t\,dW_t$ starting at $u > 0$,
its hitting time of $(-\infty, 0]$ (`affineKillingTime`), and establishes its probabilistic
representation for `affineResolventOp` under standard Lean axioms:

1. **Pathwise affine diffusion and killing time** (`affineExpFactorPath`, `affineDiffusionPath`,
   `affineKillingTime`): canonical constructors, positivity and continuity properties, and
   non-attainment of $0$ when $c \ge 0$.
2. **Itô process characterization** (`isItoProcess_affineDiffusionPath`): `affineDiffusionPath` is
   a continuous Brownian Itô process with drift $a Y_t + c$ and diffusion $\sigma Y_t$.
3. **Killed resolvent identity and exponential stopping law**
   (`integral_killed_affineDiffusionPath_eq_affineResolventOp`, `probReal_lt_affineKillingTime_eq`):
   for bounded Borel-measurable $f$ on $(0, \infty)$ and $\lambda > 0$, the expected
   $\lambda$-discounted occupation integral up to `affineKillingTime` equals `affineResolventOp`,
   and for $c < 0$ the survival probability at an independent exponential horizon equals
   $1 - \psi_\downarrow(u)/\psi_\downarrow(0^+)$.
4. **Wiener-space witness** (`exists_killed_affineDiffusion_witness`): non-vacuity witness on
   `canonicalWienerMeasure` realizing all hypotheses jointly.

## Main declarations

* `ProbabilityTheory.affineExpFactorPath`, `ProbabilityTheory.affineDiffusionPath`,
  `ProbabilityTheory.affineKillingTime`, `ProbabilityTheory.isItoProcess_affineDiffusionPath`.
* `ProbabilityTheory.integral_killed_affineDiffusionPath_eq_affineResolventOp`,
  `ProbabilityTheory.probReal_lt_affineKillingTime_eq`.
* `ProbabilityTheory.exists_killed_affineDiffusion_witness`.

## References

* Platon Promyslov, *Smoothness of the survival probability in models with a random environment:
  the annuity and mixed cases*, arXiv:2608.06565 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pathwise affine diffusion and killing time -/

section PathDefinitions

/-- Exponential integrating factor $\exp\bigl((a - \sigma^2/2)t + \sigma w_t\bigr)$ along a
path $w : \mathbb{R}_{\ge 0} \to \mathbb{R}$. -/
def affineExpFactorPath (a σ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * w t)

/-- Definitional function equality for `ProbabilityTheory.affineExpFactorPath`. -/
theorem affineExpFactorPath_def (a σ : ℝ) (w : ℝ≥0 → ℝ) :
    affineExpFactorPath a σ w =
      fun t : ℝ≥0 ↦ Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * w t) := by
  ext t; rw [affineExpFactorPath.eq_1]

/-- Pointwise evaluation of `ProbabilityTheory.affineExpFactorPath`. -/
@[simp, grind =]
theorem affineExpFactorPath_apply (a σ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    affineExpFactorPath a σ w t = Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * w t) := by
  rw [affineExpFactorPath.eq_1]

/-- Strict positivity of `affineExpFactorPath`. -/
theorem affineExpFactorPath_pos (a σ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    0 < affineExpFactorPath a σ w t := by
  rw [affineExpFactorPath_apply]; exact Real.exp_pos _

/-- At $t = 0$, `affineExpFactorPath` equals $1$ whenever $w_0 = 0$. -/
theorem affineExpFactorPath_zero (a σ : ℝ) {w : ℝ≥0 → ℝ} (hw0 : w 0 = 0) :
    affineExpFactorPath a σ w 0 = 1 := by
  simp [affineExpFactorPath_apply, hw0]

/-- Path continuity of `affineExpFactorPath` from continuity of $w$. -/
theorem continuous_affineExpFactorPath (a σ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (affineExpFactorPath a σ w) := by
  rw [affineExpFactorPath_def]
  exact ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hw)).rexp

/-- Pathwise affine-coefficient diffusion starting at $u$:
$Y_t = E_t \bigl(u + c \int_0^t E_s^{-1}\,ds\bigr)$. -/
def affineDiffusionPath (a c σ u : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  affineExpFactorPath a σ w t *
    (u + c * ∫ s in (0 : ℝ)..(t : ℝ), (affineExpFactorPath a σ w s.toNNReal)⁻¹)

/-- Definitional function equality for `ProbabilityTheory.affineDiffusionPath`. -/
theorem affineDiffusionPath_def (a c σ u : ℝ) (w : ℝ≥0 → ℝ) :
    affineDiffusionPath a c σ u w = fun t : ℝ≥0 ↦
      affineExpFactorPath a σ w t *
        (u + c * ∫ s in (0 : ℝ)..(t : ℝ), (affineExpFactorPath a σ w s.toNNReal)⁻¹) := by
  ext t; rw [affineDiffusionPath.eq_1]

/-- Pointwise evaluation of `ProbabilityTheory.affineDiffusionPath`. -/
@[simp, grind =]
theorem affineDiffusionPath_apply (a c σ u : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    affineDiffusionPath a c σ u w t =
      affineExpFactorPath a σ w t *
        (u + c * ∫ s in (0 : ℝ)..(t : ℝ), (affineExpFactorPath a σ w s.toNNReal)⁻¹) := by
  rw [affineDiffusionPath.eq_1]

/-- At $t = 0$, `affineDiffusionPath` equals $u$ whenever $w_0 = 0$. -/
theorem affineDiffusionPath_zero (a c σ u : ℝ) {w : ℝ≥0 → ℝ} (hw0 : w 0 = 0) :
    affineDiffusionPath a c σ u w 0 = u := by
  simp [affineDiffusionPath_apply, hw0]

/-- Path continuity of `affineDiffusionPath` from continuity of $w$. -/
theorem continuous_affineDiffusionPath (a c σ u : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (affineDiffusionPath a c σ u w) := by
  rw [affineDiffusionPath_def]
  have hE := continuous_affineExpFactorPath a σ hw
  have hinv : Continuous (fun s : ℝ ↦ (affineExpFactorPath a σ w s.toNNReal)⁻¹) :=
    (hE.comp continuous_real_toNNReal).inv₀ fun _ ↦ (affineExpFactorPath_pos _ _ _ _).ne'
  have hint := (intervalIntegral.continuous_primitive (μ := volume)
    (fun x y ↦ hinv.intervalIntegrable x y) 0).comp NNReal.continuous_coe
  exact hE.mul (continuous_const.add (continuous_const.mul hint))

/-- Lower bound $u E_t \le Y_t$ for nonnegative additive drift $c \ge 0$. -/
theorem affineDiffusionPath_ge_mul_affineExpFactorPath (a : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (σ u : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    u * affineExpFactorPath a σ w t ≤ affineDiffusionPath a c σ u w t := by
  have hint_nn := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg fun s _ ↦
    (inv_pos.mpr (affineExpFactorPath_pos a σ w s.toNNReal)).le
  rw [affineDiffusionPath_apply, mul_comm u]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hc hint_nn))
    (affineExpFactorPath_pos a σ w t).le

/-- First hitting time of $(-\infty, 0]$ (killing time at the origin) for `affineDiffusionPath`. -/
def affineKillingTime {Ω : Type*} (a c σ u : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  Function.hittingAfter (fun t ↦ affineDiffusionPath a c σ u (W · ω) t) (Iic 0) 0

/-- Definitional function equality for `ProbabilityTheory.affineKillingTime`. -/
theorem affineKillingTime_def {Ω : Type*} (a c σ u : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    affineKillingTime a c σ u W =
      fun ω ↦ Function.hittingAfter (fun t ↦ affineDiffusionPath a c σ u (W · ω) t) (Iic 0) 0 := by
  ext ω; rw [affineKillingTime.eq_1]

/-- Pointwise evaluation of `ProbabilityTheory.affineKillingTime`. -/
@[simp, grind =]
theorem affineKillingTime_apply {Ω : Type*} (a c σ u : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    affineKillingTime a c σ u W ω =
      Function.hittingAfter (fun t ↦ affineDiffusionPath a c σ u (W · ω) t) (Iic 0) 0 := by
  rw [affineKillingTime.eq_1]

/-- Strict positivity of `affineDiffusionPath` strictly before `affineKillingTime`. -/
theorem affineDiffusionPath_pos_of_lt_affineKillingTime {Ω : Type*} {a c σ u : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < affineKillingTime a c σ u W ω) :
    0 < affineDiffusionPath a c σ u (W · ω) t := by
  rw [affineKillingTime_apply] at ht
  simpa only [mem_Iic, not_le] using Function.notMem_of_lt_hittingAfter (bot_le : (0 : ℝ≥0) ≤ t) ht

/-- When $c \ge 0$ and $u > 0$, `affineDiffusionPath` never hits $(-\infty, 0]$, so
`affineKillingTime` equals $\infty$. -/
theorem affineKillingTime_eq_top_of_nonneg {Ω : Type*} {a c : ℝ} (hc : 0 ≤ c) (σ : ℝ)
    {u : ℝ} (hu : 0 < u) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    affineKillingTime a c σ u W ω = ⊤ := by
  rw [affineKillingTime_apply, Function.hittingAfter_eq_top_iff]
  intro t _ ht_mem
  have hpos := lt_of_lt_of_le (mul_pos hu (affineExpFactorPath_pos a σ (W · ω) t))
    (affineDiffusionPath_ge_mul_affineExpFactorPath a hc σ u (W · ω) t)
  exact not_le_of_gt hpos ht_mem

end PathDefinitions

/-! ### 2. Itô process characterization of `affineDiffusionPath` -/

section ItoCharacterization

private lemma integral_Ioc_nnvolume_eq_intervalIntegral_of_le {a b : ℝ≥0} (hab : a ≤ b)
    (g : ℝ → ℝ) :
    ∫ s in Ioc a b, g s ∂nnvolume = ∫ x in (a : ℝ)..(b : ℝ), g x := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext s; simp
  have hmap : (nnvolume.restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict_of_subset
        fun _ (hx : _ ∈ Ioc _ _) ↦ a.coe_nonneg.trans hx.1.le]
  have hint := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc a b)) (g := g)
  rw [hmap] at hint
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), hint]

private lemma isItoProcess_of_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (u : ℝ) {μ : ℝ≥0 → Ω → ℝ} (hμ_pred : IsStronglyPredictable ℱ μ)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    IsItoProcess ℱ W P (fun t ω ↦ u + ∫ s in Ioc 0 t, μ s ω ∂nnvolume) μ 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc, stronglyMeasurable_const.add (isStronglyPredictable_integral_Ioc hμ_pred),
    hμ_int.mono fun _ hω ↦ continuous_const.add (continuous_integral_Ioc_of_forall_integrable hω),
    hμ_pred, hμ_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp [h0 t]

private lemma isItoProcess_smul_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (α : ℝ) (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ α * X t ω) (fun t ω ↦ α * μ t ω)
      (fun t ω ↦ α * σ t ω) := by
  have hd1 : deriv (fun x : ℝ ↦ α * x) = fun _ ↦ α := by ext x; simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ α * x)) = 0 := by rw [hd1]; ext x; simp
  simpa [hd2, hd1] using hX.comp_contDiff (contDiff_const.mul contDiff_id)

private lemma isItoProcess_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ₁ σ₁ Y μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ₁ σ₁) (hY : IsItoProcess ℱ W P Y μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X t ω * Y t ω)
      (fun t ω ↦ X t ω * μ₂ t ω + μ₁ t ω * Y t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X t ω * σ₂ t ω + σ₁ t ω * Y t ω) := by
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (fun x : ℝ ↦ 2 * x) = fun _ ↦ (2 : ℝ) := by ext x; simp
  have h1 := (hX.add hY).comp_contDiff hF
  have h2 := (hX.add (isItoProcess_smul_const (-1) hY)).comp_contDiff hF
  have hcomb := isItoProcess_smul_const (1 / 4 : ℝ) (h1.add (isItoProcess_smul_const (-1) h2))
  simp only [hd1, hd2, Pi.add_apply] at hcomb
  have hX_eq : (fun t ω ↦ (1 / 4 : ℝ) *
      ((X t ω + Y t ω) ^ 2 + -1 * (X t ω + -1 * Y t ω) ^ 2)) =
      fun t ω ↦ X t ω * Y t ω := by ext t ω; ring
  have hμ_eq : (fun t ω ↦ (1 / 4 : ℝ) *
      ((2 * (X t ω + Y t ω) * (μ₁ t ω + μ₂ t ω) + (1 / 2) * 2 * (σ₁ t ω + σ₂ t ω) ^ 2) +
        -1 * (2 * (X t ω + -1 * Y t ω) * (μ₁ t ω + -1 * μ₂ t ω) +
          (1 / 2) * 2 * (σ₁ t ω + -1 * σ₂ t ω) ^ 2))) =
      fun t ω ↦ X t ω * μ₂ t ω + μ₁ t ω * Y t ω + σ₁ t ω * σ₂ t ω := by ext t ω; ring
  have hσ_eq : (fun t ω ↦ (1 / 4 : ℝ) * (2 * (X t ω + Y t ω) * (σ₁ t ω + σ₂ t ω) +
      -1 * (2 * (X t ω + -1 * Y t ω) * (σ₁ t ω + -1 * σ₂ t ω)))) =
      fun t ω ↦ X t ω * σ₂ t ω + σ₁ t ω * Y t ω := by ext t ω; ring
  rwa [hX_eq, hμ_eq, hσ_eq] at hcomb

private lemma isItoProcess_exp_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω)) (α β : ℝ) :
    IsItoProcess ℱ W P
      (fun t ω ↦ Real.exp (α * (t : ℝ) + β * W t ω))
      (fun t ω ↦ (α + β ^ 2 / 2) * Real.exp (α * (t : ℝ) + β * W t ω))
      (fun t ω ↦ β * Real.exp (α * (t : ℝ) + β * W t ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWp : IsStronglyPredictable ℱ W :=
    (show StronglyAdapted ℱ W from
      fun t ↦ (hW.adapted t).stronglyMeasurable).isStronglyPredictable_of_continuous hc
  let μα : ℝ≥0 → Ω → ℝ := fun _ _ ↦ α
  have hT : IsItoProcess ℱ W P (fun (t : ℝ≥0) (_ : Ω) ↦ α * (t : ℝ)) μα 0 := by
    have hb := isItoProcess_of_integral hW (.of_forall hc) 0
      ((show StronglyAdapted ℱ μα from
        fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous
        fun _ ↦ continuous_const)
      (.of_forall fun _ _ ↦ integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
    have heq : (fun (t : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) + ∫ _ in Ioc 0 t, α ∂nnvolume) =
        fun (t : ℝ≥0) (_ : Ω) ↦ α * (t : ℝ) := by
      ext t _
      rw [zero_add, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm]
    exact heq ▸ hb
  have hE := (hT.add (isItoProcess_smul_const β
    (IsItoProcess.of_brownian hW (.of_forall hc) hWp))).comp_contDiff contDiff_exp
  have hμ : (fun (t : ℝ≥0) ω ↦ deriv Real.exp (α * (t : ℝ) + β * W t ω) * (μα t ω + β * 0) +
        (1 / 2) * deriv (deriv Real.exp) (α * (t : ℝ) + β * W t ω) * (0 + β * 1) ^ 2) =
      fun (t : ℝ≥0) ω ↦ (α + β ^ 2 / 2) * Real.exp (α * (t : ℝ) + β * W t ω) := by
    ext t ω; simp only [Real.deriv_exp, μα]; ring
  have hσ : (fun (t : ℝ≥0) ω ↦ deriv Real.exp (α * (t : ℝ) + β * W t ω) * (0 + β * 1)) =
      fun (t : ℝ≥0) ω ↦ β * Real.exp (α * (t : ℝ) + β * W t ω) := by
    ext t ω; simp only [Real.deriv_exp]; ring
  simpa only [Pi.add_apply, Pi.zero_apply, Pi.one_apply, hμ, hσ] using hE

/-- Pathwise `affineDiffusionPath` driven by a continuous filtered pre-Brownian motion `W`
starting at `0` is a continuous Brownian Itô process with drift `a * Y + c` and diffusion
`σ * Y`. -/
theorem isItoProcess_affineDiffusionPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω))
    (_h0 : ∀ ω, W 0 ω = 0) (a c σ u : ℝ) :
    IsItoProcess ℱ W P
      (fun t ω ↦ affineDiffusionPath a c σ u (W · ω) t)
      (fun t ω ↦ a * affineDiffusionPath a c σ u (W · ω) t + c)
      (fun t ω ↦ σ * affineDiffusionPath a c σ u (W · ω) t) := by
  have hE_raw := isItoProcess_exp_add_brownian hW hc (a - σ ^ 2 / 2) σ
  have hE_eq : (fun (t : ℝ≥0) ω ↦ Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω)) =
      fun (t : ℝ≥0) ω ↦ affineExpFactorPath a σ (W · ω) t := by
    ext t ω; rw [affineExpFactorPath_apply]
  have hE_μ : (fun (t : ℝ≥0) ω ↦ (a - σ ^ 2 / 2 + σ ^ 2 / 2) *
        Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω)) =
      fun (t : ℝ≥0) ω ↦ a * affineExpFactorPath a σ (W · ω) t := by
    ext t ω; rw [affineExpFactorPath_apply]; ring
  have hE_σ : (fun (t : ℝ≥0) ω ↦ σ * Real.exp ((a - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω)) =
      fun (t : ℝ≥0) ω ↦ σ * affineExpFactorPath a σ (W · ω) t := by
    ext t ω; rw [affineExpFactorPath_apply]
  rw [hE_eq, hE_μ, hE_σ] at hE_raw
  let μJ : ℝ≥0 → Ω → ℝ := fun t ω ↦ c * (affineExpFactorPath a σ (W · ω) t)⁻¹
  have hμJ_pred : IsStronglyPredictable ℱ μJ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((hE_raw.isStronglyPredictable_X.measurable.inv).const_mul c).stronglyMeasurable
  have hμJ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μJ s ω) (Ioc 0 T) nnvolume :=
    .of_forall fun ω _ ↦
      (continuous_const.mul ((continuous_affineExpFactorPath a σ (hc ω)).inv₀
        fun _ ↦ (affineExpFactorPath_pos _ _ _ _).ne')).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hprod := isItoProcess_mul hE_raw (isItoProcess_of_integral hW (.of_forall hc) u hμJ_pred
    hμJ_int)
  simp only [Pi.zero_apply] at hprod
  have hint_eq (t : ℝ≥0) (ω : Ω) :
      ∫ s in Ioc 0 t, μJ s ω ∂nnvolume =
        c * ∫ s in (0 : ℝ)..(t : ℝ), (affineExpFactorPath a σ (W · ω) s.toNNReal)⁻¹ := by
    let g : ℝ → ℝ := fun x ↦ (affineExpFactorPath a σ (W · ω) x.toNNReal)⁻¹
    dsimp only [μJ]
    rw [integral_const_mul,
      show (fun s : ℝ≥0 ↦ (affineExpFactorPath a σ (W · ω) s)⁻¹) = fun s : ℝ≥0 ↦ g (s : ℝ) from
        funext fun s ↦ by simp only [g, Real.toNNReal_coe],
      integral_Ioc_nnvolume_eq_intervalIntegral_of_le (show (0 : ℝ≥0) ≤ t from bot_le),
      NNReal.coe_zero]
  have hX_fin : (fun t ω ↦ affineExpFactorPath a σ (W · ω) t *
        (u + ∫ s in Ioc 0 t, μJ s ω ∂nnvolume)) =
      fun t ω ↦ affineDiffusionPath a c σ u (W · ω) t := by
    ext t ω; rw [affineDiffusionPath_apply, hint_eq]
  have hμ_fin : (fun t ω ↦ affineExpFactorPath a σ (W · ω) t * μJ t ω +
        (a * affineExpFactorPath a σ (W · ω) t) * (u + ∫ s in Ioc 0 t, μJ s ω ∂nnvolume) +
        (σ * affineExpFactorPath a σ (W · ω) t) * 0) =
      fun t ω ↦ a * affineDiffusionPath a c σ u (W · ω) t + c := by
    ext t ω
    have hEpos := (affineExpFactorPath_pos a σ (W · ω) t).ne'
    dsimp only [μJ]
    rw [mul_zero, add_zero, mul_comm c, ← mul_assoc, mul_inv_cancel₀ hEpos, one_mul,
      affineDiffusionPath_apply, hint_eq]; ring
  have hσ_fin : (fun t ω ↦ affineExpFactorPath a σ (W · ω) t * 0 +
        (σ * affineExpFactorPath a σ (W · ω) t) * (u + ∫ s in Ioc 0 t, μJ s ω ∂nnvolume)) =
      fun t ω ↦ σ * affineDiffusionPath a c σ u (W · ω) t := by
    ext t ω; rw [mul_zero, zero_add, affineDiffusionPath_apply, hint_eq]; ring
  rwa [hX_fin, hμ_fin, hσ_fin] at hprod

end ItoCharacterization

/-! ### 3. Killed resolvent identity for bounded measurable payoffs -/

section KilledResolvent

private lemma measurable_if_pos_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) :
    Measurable (fun x : ℝ ↦ if 0 < x then g x else 0) := by
  classical
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hpre : (fun x : ℝ ↦ if 0 < x then g x else 0) ⁻¹' s =
      (Ioi 0 ∩ g ⁻¹' s) ∪ (if (0 : ℝ) ∈ s then (Ioi 0)ᶜ else ∅) := by
    ext x; by_cases hx : 0 < x <;> by_cases hs0 : (0 : ℝ) ∈ s <;> simp [hx, hs0, not_lt.mp]
  rw [hpre]
  refine (hg.isOpen_inter_preimage isOpen_Ioi hs).measurableSet.union ?_
  split_ifs
  exacts [isOpen_Ioi.measurableSet.compl, MeasurableSet.empty]

private lemma affineKillingTime_eq_levelPassageTime {Ω : Type*} (a c σ u : ℝ)
    (W : ℝ≥0 → Ω → ℝ) :
    affineKillingTime a c σ u W =
      levelPassageTime (fun t ω ↦ -affineDiffusionPath a c σ u (W · ω) t) 0 := by
  ext ω
  rw [affineKillingTime_apply, levelPassageTime_def,
    show (fun t ↦ -affineDiffusionPath a c σ u (W · ω) t) =
      Neg.neg ∘ fun t ↦ affineDiffusionPath a c σ u (W · ω) t from rfl,
    Function.hittingAfter_comp]
  congr 1; ext x; simp

private lemma norm_killed_ite_le {P : Prop} [Decidable P] {lam t v M : ℝ} (hM_nn : 0 ≤ M)
    (hv : P → |v| ≤ M) :
    ‖if P then Real.exp (-lam * t) * v else 0‖ ≤ Real.exp (-lam * t) * M := by
  rw [Real.norm_eq_abs]
  by_cases h : P
  · rw [ite_eq_left h, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hv h) (Real.exp_pos _).le
  · rw [ite_eq_right h, abs_zero]; exact mul_nonneg (Real.exp_pos _).le hM_nn

private lemma norm_killed_ite_le_const {P : Prop} [Decidable P] {lam t v M : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) (hM_nn : 0 ≤ M) (hv : P → |v| ≤ M) :
    ‖if P then Real.exp (-lam * t) * v else 0‖ ≤ M :=
  (norm_killed_ite_le hM_nn hv).trans (mul_le_of_le_one_left hM_nn
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)))

private lemma integrable_killed_integrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a c σ lam u M : ℝ} (hlam : 0 < lam) (hM_nn : 0 ≤ M) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M) :
    Integrable (fun p : ℝ × Ω ↦
      if (p.1.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W p.2 then
        Real.exp (-lam * p.1) * f (affineDiffusionPath a c σ u (W · p.2) p.1.toNNReal)
      else 0) ((volume.restrict (Ioi 0)).prod P) ∧
    (∀ ω : Ω, IntegrableOn (fun t : ℝ ↦
      if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
        Real.exp (-lam * t) * f (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
      else 0) (Ioi 0)) ∧
    Integrable (fun ω : Ω ↦ ∫ t in Ioi (0 : ℝ),
      if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
        Real.exp (-lam * t) * f (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
      else 0) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ affineDiffusionPath a c σ u (W · ω) t
  have hcY : ∀ ω, Continuous (Y · ω) := fun ω ↦ continuous_affineDiffusionPath a c σ u (hc ω)
  have hmY : ∀ t : ℝ≥0, Measurable (Y t) := fun t ↦
    ((isItoProcess_affineDiffusionPath hW hc h0 a c σ u).stronglyAdapted_X t).measurable.mono
      (ℱ.le t) le_rfl
  have hY_joint : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hcY hmY
  have hζ_meas : Measurable (affineKillingTime a c σ u W) := by
    rw [affineKillingTime_eq_levelPassageTime]
    exact measurable_levelPassageTime (fun t ↦ (hmY t).neg) (fun ω ↦ (hcY ω).neg) 0
  have hm_prod : Measurable (fun p : ℝ × Ω ↦
      if (p.1.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W p.2 then
        Real.exp (-lam * p.1) * f (Y p.1.toNNReal p.2) else 0) :=
    (((measurable_const.mul measurable_fst).exp).mul (hf_meas.comp (hY_joint.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)))).ite
      (measurableSet_lt (WithTop.measurable_coe.comp
        (continuous_real_toNNReal.measurable.comp measurable_fst))
        (hζ_meas.comp measurable_snd)) measurable_const
  have hint_prod : Integrable (fun p : ℝ × Ω ↦
      if (p.1.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W p.2 then
        Real.exp (-lam * p.1) * f (Y p.1.toNNReal p.2) else 0)
      ((volume.restrict (Ioi 0)).prod P) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_prod (integrable_const M)).mono'
      hm_prod.aestronglyMeasurable (.of_forall fun p ↦ norm_killed_ite_le hM_nn fun h ↦
        hf_bdd _ (affineDiffusionPath_pos_of_lt_affineKillingTime h))
  have hint_sec (ω : Ω) : IntegrableOn (fun t : ℝ ↦
      if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
        Real.exp (-lam * t) * f (Y t.toNNReal ω) else 0) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const M).mono'
      (hm_prod.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun t ↦ norm_killed_ite_le hM_nn fun h ↦
        hf_bdd _ (affineDiffusionPath_pos_of_lt_affineKillingTime h))
  exact ⟨hint_prod, hint_sec, hint_prod.integral_prod_right⟩

private lemma integral_killed_affineDiffusionPath_eq_of_continuousOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a c σ lam u : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hu : 0 < u) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0))
    (hf_bdd : ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M) :
    ∫ ω, (∫ t in Ioi (0 : ℝ),
      if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
        Real.exp (-lam * t) * f (affineDiffusionPath a c σ u (W · ω) t.toNNReal) else 0) ∂P =
      affineResolventOp a c σ lam f u := by
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M := fun v hv ↦ (hM₀ v hv).trans (le_max_left _ _)
  have hf_meas_Ioi : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioi
  have hM_ae : ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M :=
    (ae_restrict_mem measurableSet_Ioi).mono hM
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ affineDiffusionPath a c σ u (W · ω) t
  have hY := isItoProcess_affineDiffusionPath hW hc h0 a c σ u
  have hcY : ∀ ω, Continuous (Y · ω) := fun ω ↦ continuous_affineDiffusionPath a c σ u (hc ω)
  have hY0 : ∀ ω, Y 0 ω = u := fun ω ↦ affineDiffusionPath_zero a c σ u (h0 ω)
  have hmY : ∀ t : ℝ≥0, Measurable (Y t) :=
    fun t ↦ (hY.stronglyAdapted_X t).measurable.mono (ℱ.le t) le_rfl
  have hY_joint : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hcY hmY
  let v₀ : ℝ → ℝ := fun x ↦ if 0 < x then affineResolventOp a c σ lam f x else 0
  have hv₀_cd := contDiffOn_two_affineResolventOp a c σ lam hσ hlam hf_cont ⟨M, hM⟩
  have hv₀_meas : Measurable v₀ := measurable_if_pos_of_continuousOn hv₀_cd.continuousOn
  have hv₀_abs (x : ℝ) : |v₀ x| ≤ M / lam := by
    by_cases hx : 0 < x
    · dsimp only [v₀]; rw [ite_eq_left hx]
      exact affineResolventOp_abs_le a c σ lam hσ hlam hx hM_nn hf_meas_Ioi hM_ae
    · dsimp only [v₀]; rw [ite_eq_right hx, abs_zero]; exact div_nonneg hM_nn hlam.le
  let f₀ : ℝ → ℝ := fun x ↦ if 0 < x then f x else 0
  have hf₀_meas : Measurable f₀ := measurable_if_pos_of_continuousOn hf_cont
  have hf₀_bdd : ∀ v ∈ Ioi (0 : ℝ), |f₀ v| ≤ M := fun v hv ↦ by
    dsimp only [f₀]; rw [ite_eq_left (mem_Ioi.mp hv)]; exact hM v hv
  let aₙ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let bₙ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let τ_dn (n : ℕ) := levelPassageTime (fun t ω ↦ -Y t ω) (-aₙ n)
  let τ_up (n : ℕ) := levelPassageTime Y (bₙ n)
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (τ_dn n ω) (τ_up n ω)
  have hτ_st (n : ℕ) : IsStoppingTime ℱ (τ n) :=
    (isStoppingTime_levelPassageTime (fun t ↦ (hY.stronglyAdapted_X t).measurable.neg)
      (fun ω ↦ (hcY ω).neg) (-aₙ n)).min
      (isStoppingTime_levelPassageTime (fun t ↦ (hY.stronglyAdapted_X t).measurable) hcY (bₙ n))
  have hτ_meas (n : ℕ) : Measurable (τ n) :=
    (measurable_levelPassageTime (fun t ↦ (hmY t).neg) (fun ω ↦ (hcY ω).neg) (-aₙ n)).min
      (measurable_levelPassageTime hmY hcY (bₙ n))
  let ζ := affineKillingTime a c σ u W
  have hζ_eq : ζ = levelPassageTime (fun t ω ↦ -Y t ω) 0 :=
    affineKillingTime_eq_levelPassageTime a c σ u W
  have hζ_meas : Measurable ζ := by
    rw [hζ_eq]; exact measurable_levelPassageTime (fun t ↦ (hmY t).neg) (fun ω ↦ (hcY ω).neg) 0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max u u⁻¹)
  have ha_lt (n : ℕ) (hn : N₀ ≤ n) : aₙ n < u := by
    have h1 : u⁻¹ < (n : ℝ) + 1 := (lt_of_le_of_lt (le_max_right _ _) hN₀).trans_le (by
      exact_mod_cast Nat.le_add_right_of_le hn)
    simpa [aₙ, one_div] using inv_lt_of_inv_lt₀ hu h1
  have hb_gt (n : ℕ) (hn : N₀ ≤ n) : u < bₙ n :=
    (lt_of_le_of_lt (le_max_left _ _) hN₀).trans_le (by
      dsimp [bₙ]; exact_mod_cast Nat.le_add_right_of_le hn)
  have hτ_mem (n : ℕ) (hn : N₀ ≤ n) (ω : Ω) (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) ≤ τ n ω) :
      Y s ω ∈ Icc (aₙ n) (bₙ n) := by
    refine ⟨?_, ?_⟩
    · have h1 := hs.trans (min_le_left _ _)
      by_cases hfin : τ_dn n ω < ⊤
      · linarith [(levelPassageTime_spec_of_lt_top (hcY ω).neg
          (show -Y 0 ω ≤ -aₙ n by rw [hY0 ω]; linarith [ha_lt n hn]) hfin).2 s h1]
      · have hlt : (s : WithTop ℝ≥0) < Function.hittingAfter (fun t ↦ -Y t ω) (Ici (-aₙ n)) 0 := by
          change (s : WithTop ℝ≥0) < τ_dn n ω
          rw [top_le_iff.mp (not_lt.mp hfin)]; exact WithTop.coe_lt_top s
        have hnot := Function.notMem_of_lt_hittingAfter (bot_le : (0 : ℝ≥0) ≤ s) hlt
        simp only [mem_Ici, not_le] at hnot; linarith
    · have h2 := hs.trans (min_le_right _ _)
      by_cases hfin : τ_up n ω < ⊤
      · exact (levelPassageTime_spec_of_lt_top (hcY ω)
          (show Y 0 ω ≤ bₙ n by rw [hY0 ω]; exact (hb_gt n hn).le) hfin).2 s h2
      · have hlt : (s : WithTop ℝ≥0) < Function.hittingAfter (fun t ↦ Y t ω) (Ici (bₙ n)) 0 := by
          change (s : WithTop ℝ≥0) < τ_up n ω
          rw [top_le_iff.mp (not_lt.mp hfin)]; exact WithTop.coe_lt_top s
        have hnot := Function.notMem_of_lt_hittingAfter (bot_le : (0 : ℝ≥0) ≤ s) hlt
        simp only [mem_Ici, not_le] at hnot; exact hnot.le
  have hint_B_sec (n : ℕ) (hn : N₀ ≤ n) (t : ℝ≥0) :
      Integrable (fun ω ↦ ∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
        Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume) P ∧
      ∀ ω, IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then
        Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) (Ioc 0 t) nnvolume := by
    have heq_f₀ : (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then
          Real.exp (-lam * (p.1 : ℝ)) * f (Y p.1 p.2) else 0) =
        fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then
          Real.exp (-lam * (p.1 : ℝ)) * f₀ (Y p.1 p.2) else 0 := by
      ext ⟨s, ω⟩
      by_cases hst : (s : WithTop ℝ≥0) ≤ τ n ω
      · have hpos : 0 < Y s ω := lt_of_lt_of_le (by positivity) (hτ_mem n hn ω s hst).1
        dsimp only [f₀]; rw [ite_eq_left hst, ite_eq_left hst, ite_eq_left hpos]
      · rw [ite_eq_right hst, ite_eq_right hst]
    have hm_B : Measurable (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then
        Real.exp (-lam * (p.1 : ℝ)) * f (Y p.1 p.2) else 0) := by
      rw [heq_f₀]
      exact (((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).exp
        ).mul (hf₀_meas.comp hY_joint)).ite (measurableSet_le
          (WithTop.measurable_coe.comp measurable_fst) ((hτ_meas n).comp measurable_snd))
          measurable_const
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hpt (s : ℝ≥0) (ω : Ω) : ‖if (s : WithTop ℝ≥0) ≤ τ n ω then
        Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0‖ ≤ M :=
      norm_killed_ite_le_const hlam s.coe_nonneg hM_nn fun hst ↦
        hM _ (lt_of_lt_of_le (by positivity) (hτ_mem n hn ω s hst).1)
    have hprod : Integrable (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then
        Real.exp (-lam * (p.1 : ℝ)) * f (Y p.1 p.2) else 0)
        ((nnvolume.restrict (Ioc 0 t)).prod P) :=
      (integrable_const M).mono' hm_B.aestronglyMeasurable (.of_forall fun p ↦ hpt p.1 p.2)
    exact ⟨hprod.integral_prod_right, fun ω ↦ (integrable_const M).mono'
      (hm_B.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s ↦ hpt s ω)⟩
  let sₙ (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ n ω)).untopD 0
  have h_fixed_t (n : ℕ) (hn : N₀ ≤ n) (t : ℝ≥0) :
      ∫ ω, Real.exp (-lam * (sₙ n t ω : ℝ)) * v₀ (Y (sₙ n t ω) ω) ∂P +
        ∫ ω, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
            Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume) ∂P =
        v₀ u := by
    let Uₙ : Set ℝ := Ioo (1 / (2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1))
    have hU_sub : Uₙ ⊆ Ioi 0 := fun _ hx ↦ lt_trans (by positivity) hx.1
    have hIcc_sub : Icc (aₙ n) (bₙ n) ⊆ Uₙ := fun _ hx ↦ ⟨(one_div_lt_one_div_of_lt
      (by positivity) (by linarith)).trans_le hx.1, hx.2.trans_lt (by dsimp [bₙ]; linarith)⟩
    have hv₀_U : ContDiffOn ℝ 2 v₀ Uₙ := (hv₀_cd.mono hU_sub).congr fun x hx ↦ by
      dsimp only [v₀]; rw [ite_eq_left (mem_Ioi.mp (hU_sub hx))]
    have hZ := hY.stoppedProcess_comp_contDiffOn (hτ_st n) isOpen_Ioo hv₀_U hv₀_meas
      (.of_forall fun ω s hs ↦ hIcc_sub (hτ_mem n hn ω s hs))
    have hD_raw := isItoProcess_exp_add_brownian hW hc (-lam) 0
    have hD : IsItoProcess ℱ W P (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (-lam * (s : ℝ)))
        (fun (s : ℝ≥0) (_ : Ω) ↦ -lam * Real.exp (-lam * (s : ℝ))) 0 := by
      have hz0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := funext fun _ ↦ funext fun _ ↦ rfl
      exact hz0 ▸ by
        simpa only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div] using hD_raw
    have hPₙ := isItoProcess_mul hD hZ
    simp only [Pi.zero_apply] at hPₙ
    have hv₀_ode : ∀ x ∈ Icc (aₙ n) (bₙ n),
        deriv v₀ x * (a * x + c) + (1 / 2) * deriv (deriv v₀) x * (σ * x) ^ 2 =
          lam * v₀ x - f x := fun x hx ↦ by
      have hx0 : 0 < x := mem_Ioi.mp (hU_sub (hIcc_sub hx))
      have hev : v₀ =ᶠ[𝓝 x] affineResolventOp a c σ lam f :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx0) fun y (hy : y ∈ Ioi 0) ↦ by
          change v₀ y = affineResolventOp a c σ lam f y
          dsimp only [v₀]; rw [ite_eq_left (mem_Ioi.mp hy)]
      have hev' : deriv v₀ =ᶠ[𝓝 x] deriv (affineResolventOp a c σ lam f) := hev.deriv
      have hode := affineDiffOp_affineResolventOp a c σ lam hσ hlam hf_cont ⟨M, hM⟩ hx0
      rw [affineDiffOp_apply] at hode
      rw [hev.deriv_eq, hev'.deriv_eq, show v₀ x = affineResolventOp a c σ lam f x from by
        dsimp only [v₀]; rw [ite_eq_left hx0]]
      linarith
    let Zₙ := MeasureTheory.stoppedProcess (fun s ω ↦ v₀ (Y s ω)) (τ n)
    let σPₙ : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Real.exp (-lam * (s : ℝ)) *
      if (s : WithTop ℝ≥0) ≤ τ n ω then deriv v₀ (Y s ω) * (σ * Y s ω) else 0) + 0 * Zₙ s ω
    obtain ⟨Cₙ, hCₙ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hv₀_U.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono
        hIcc_sub).mul (continuousOn_const.mul continuousOn_id) :
        ContinuousOn (fun x : ℝ ↦ deriv v₀ x * (σ * x)) (Icc (aₙ n) (bₙ n)))
    have hCₙ_nn : 0 ≤ max Cₙ 0 := le_max_right _ _
    have hσ_bi : BrownianIntegrable ℱ P σPₙ := by
      refine ⟨hPₙ.locallyBrownianIntegrable_diff.isStronglyPredictable, fun T ↦ ?_⟩
      refine (memLp_const (max Cₙ 0)).mono
        (hPₙ.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
          ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
      dsimp only [Function.uncurry, σPₙ]
      rw [zero_mul, add_zero, Real.norm_of_nonneg hCₙ_nn, mul_ite, mul_zero]
      exact norm_killed_ite_le_const hlam s.coe_nonneg hCₙ_nn fun hst ↦ by
        have hbd := hCₙ (Y s ω) (hτ_mem n hn ω s hst)
        rw [Real.norm_eq_abs] at hbd; exact hbd.trans (le_max_left _ _)
    have hsₙ_coe (ω : Ω) : (sₙ n t ω : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ n ω) := by
      dsimp only [sₙ]
      cases hτ : τ n ω with
      | top => rw [min_eq_left le_top, WithTop.untopD_coe]
      | coe r => rw [← WithTop.coe_min, WithTop.untopD_coe]
    have hsₙ_le (ω : Ω) : sₙ n t ω ≤ t := by
      rw [← WithTop.coe_le_coe, hsₙ_coe]; exact min_le_left _ _
    have hsₙ_iff (ω : Ω) {s : ℝ≥0} (hs : s ≤ t) : (s : WithTop ℝ≥0) ≤ τ n ω ↔ s ≤ sₙ n t ω := by
      conv_rhs => rw [← WithTop.coe_le_coe, hsₙ_coe, le_min_iff, WithTop.coe_le_coe]
      exact (and_iff_right hs).symm
    have hsₙ_meas : Measurable (sₙ n t) :=
      (WithTop.measurable_untopD 0).comp (measurable_const.min (hτ_meas n))
    have h_ae_eq : (fun ω ↦ Real.exp (-lam * (sₙ n t ω : ℝ)) * v₀ (Y (sₙ n t ω) ω) +
          ∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
            Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume) =ᵐ[P]
        fun ω ↦ v₀ u + hW.localItoIntegral σPₙ t ω := by
      filter_upwards [hPₙ.eq_indist, hPₙ.ae_integrableOn_drift] with ω hω hω_int
      have h0le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω := WithTop.coe_zero (α := ℝ≥0) ▸ bot_le
      have h0_val : Real.exp (-lam * ((0 : ℝ≥0) : ℝ)) * Zₙ 0 ω = v₀ u := by
        simp [Zₙ, stoppedProcess_eq_of_le h0le, hY0 ω]
      have hZ_eq : Zₙ t ω = v₀ (Y (sₙ n t ω) ω) := by
        by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
        · rw [show sₙ n t ω = t from by rw [← WithTop.coe_eq_coe, hsₙ_coe, min_eq_left hle]]
          exact stoppedProcess_eq_of_le hle
        · have hlt := lt_of_not_ge hle
          rcases WithTop.ne_top_iff_exists.mp (hlt.trans (WithTop.coe_lt_top t)).ne with ⟨r, hr⟩
          have hr_eq : r = sₙ n t ω := by
            dsimp only [sₙ]; rw [← hr, min_eq_right (hr ▸ hlt.le), WithTop.untopD_coe]
          have hτ_eq : (τ n ω).untopA = sₙ n t ω := by
            rw [← hr]; unfold WithTop.untopA; rw [WithTop.untopD_coe, hr_eq]
          rw [show Zₙ t ω = stoppedProcess (fun s ω ↦ v₀ (Y s ω)) (τ n) t ω from rfl,
            stoppedProcess_eq_of_ge hlt.le, hτ_eq]
      let c₀ : ℝ := v₀ (Y (sₙ n t ω) ω)
      let A (s : ℝ≥0) : ℝ := Real.exp (-lam * (s : ℝ)) * (if (s : WithTop ℝ≥0) ≤ τ n ω then
        deriv v₀ (Y s ω) * (a * Y s ω + c) +
          (1 / 2) * deriv (deriv v₀) (Y s ω) * (σ * Y s ω) ^ 2 else 0) +
        (-lam * Real.exp (-lam * (s : ℝ))) * Zₙ s ω +
        0 * (if (s : WithTop ℝ≥0) ≤ τ n ω then deriv v₀ (Y s ω) * (σ * Y s ω) else 0)
      let B (s : ℝ≥0) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then
        Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0
      have hsum_AB : ∫ s in Ioc 0 t, (A s + B s) ∂nnvolume =
          Real.exp (-lam * (t : ℝ)) * c₀ - Real.exp (-lam * (sₙ n t ω : ℝ)) * c₀ := by
        have h_on_1 : EqOn (fun s ↦ A s + B s) 0 (Ioc 0 (sₙ n t ω)) := fun s hs ↦ by
          have hle : (s : WithTop ℝ≥0) ≤ τ n ω := (hsₙ_iff ω (hs.2.trans (hsₙ_le ω))).mpr hs.2
          have hZ_s : Zₙ s ω = v₀ (Y s ω) := stoppedProcess_eq_of_le hle
          dsimp only [A, B, Pi.zero_apply]
          rw [zero_mul, add_zero, ite_eq_left hle, ite_eq_left hle, hZ_s,
            hv₀_ode _ (hτ_mem n hn ω s hle)]; ring
        have h_on_2 : EqOn (fun s ↦ A s + B s) (fun s ↦ -lam * Real.exp (-lam * (s : ℝ)) * c₀)
            (Ioc (sₙ n t ω) t) := fun s hs ↦ by
          have hnot : ¬ (s : WithTop ℝ≥0) ≤ τ n ω := fun h ↦
            not_lt_of_ge ((hsₙ_iff ω hs.2).mp h) hs.1
          have hlt := lt_of_not_ge hnot
          rcases WithTop.ne_top_iff_exists.mp (hlt.trans (WithTop.coe_lt_top s)).ne with ⟨r, hr⟩
          have hr_eq : r = sₙ n t ω := by
            dsimp only [sₙ]
            rw [← hr, min_eq_right ((hr ▸ hlt.le).trans (WithTop.coe_le_coe.mpr hs.2)),
              WithTop.untopD_coe]
          have hs_τ : (τ n ω).untopA = sₙ n t ω := by
            rw [← hr]; unfold WithTop.untopA; rw [WithTop.untopD_coe, hr_eq]
          have hZ_s : Zₙ s ω = c₀ := by
            rw [show Zₙ s ω = v₀ (Y (τ n ω).untopA ω) from stoppedProcess_eq_of_ge hlt.le, hs_τ]
          dsimp only [A, B]; rw [zero_mul, add_zero, ite_eq_right hnot, ite_eq_right hnot,
            mul_zero, zero_add, add_zero, hZ_s]
        have hi2 : IntegrableOn (fun s : ℝ≥0 ↦ -lam * Real.exp (-lam * (s : ℝ)) * c₀)
            (Ioc (sₙ n t ω) t) nnvolume :=
          ((continuous_const.mul ((continuous_const.mul NNReal.continuous_coe).rexp)).mul
            continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ sₙ n t ω from bot_le) (hsₙ_le ω),
          setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc _ _) (h2 : _ ∈ Ioc _ _) ↦ not_lt_of_ge h1.2 h2.1)
          measurableSet_Ioc (integrableOn_zero.congr_fun h_on_1.symm measurableSet_Ioc)
          (hi2.congr_fun h_on_2.symm measurableSet_Ioc),
          setIntegral_congr_fun measurableSet_Ioc h_on_1]
        simp only [Pi.zero_apply]
        rw [integral_zero, zero_add, setIntegral_congr_fun measurableSet_Ioc h_on_2,
          integral_Ioc_nnvolume_eq_intervalIntegral_of_le (hsₙ_le ω)
            (fun x ↦ -lam * Real.exp (-lam * x) * c₀)]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ exp (-lam * x) * c₀) (fun x _ ↦ ?_)
          ((by fun_prop : Continuous fun x ↦ -lam * exp (-lam * x) * c₀).intervalIntegrable _ _)
        convert ((hasDerivAt_id' x).const_mul (-lam)).exp.mul_const c₀ using 1; ring
      have h1 := hω t
      rw [h0_val] at h1
      change Real.exp (-lam * (t : ℝ)) * Zₙ t ω =
        v₀ u + ∫ s in Ioc 0 t, A s ∂nnvolume + hW.localItoIntegral σPₙ t ω at h1
      rw [hZ_eq] at h1
      have hAB := (integral_add (hω_int t) ((hint_B_sec n hn t).2 ω)).symm
      change ∫ s in Ioc 0 t, A s ∂nnvolume + ∫ s in Ioc 0 t, B s ∂nnvolume =
        ∫ s in Ioc 0 t, (A s + B s) ∂nnvolume at hAB
      rw [hsum_AB] at hAB
      dsimp only [c₀] at h1 hAB
      change Real.exp (-lam * (sₙ n t ω : ℝ)) * v₀ (Y (sₙ n t ω) ω) +
          ∫ s in Ioc 0 t, B s ∂nnvolume =
        v₀ u + hW.localItoIntegral σPₙ t ω
      linarith
    have hint_A : Integrable (fun ω ↦ Real.exp (-lam * (sₙ n t ω : ℝ)) *
        v₀ (Y (sₙ n t ω) ω)) P := by
      have hm_A : Measurable (fun ω ↦ Real.exp (-lam * (sₙ n t ω : ℝ)) * v₀ (Y (sₙ n t ω) ω)) :=
        ((measurable_const.mul (NNReal.continuous_coe.measurable.comp hsₙ_meas)).exp).mul
          (hv₀_meas.comp (hY_joint.comp (hsₙ_meas.prodMk measurable_id)))
      refine (integrable_const (M / lam)).mono' hm_A.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hlam.le) (sₙ n t ω).coe_nonneg)
      simpa using mul_le_mul hexp (hv₀_abs _) (abs_nonneg _) zero_le_one
    have hIto_zero : ∫ ω, hW.localItoIntegral σPₙ t ω ∂P = 0 := by
      rw [integral_congr_ae ((hW.localItoIntegral_eq_itoIntegral_indist (.of_forall hc)
        hσ_bi).ae_eq_eval t)]
      exact hW.integral_itoIntegral_eq_zero (.of_forall hc) hσ_bi t
    have hint_sum := integral_congr_ae h_ae_eq
    rw [integral_add hint_A (hint_B_sec n hn t).1, integral_add (integrable_const _)
      ((hW.memLp_itoIntegral (.of_forall hc) hσ_bi t).integrable one_le_two |>.congr
        ((hW.localItoIntegral_eq_itoIntegral_indist (.of_forall hc)
          hσ_bi).ae_eq_eval t).symm),
      integral_const, smul_eq_mul, probReal_univ, one_mul, hIto_zero, add_zero] at hint_sum
    exact hint_sum
  have h_all_t (t : ℝ≥0) :
      ∫ ω, (if (t : WithTop ℝ≥0) < ζ ω then Real.exp (-lam * (t : ℝ)) * v₀ (Y t ω) else 0) ∂P +
        ∫ ω, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω then
            Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume) ∂P =
        v₀ u := by
    have hτ_dn_lim (ω : Ω) : Tendsto (fun n ↦ τ_dn n ω) atTop (𝓝 (ζ ω)) := by
      rw [hζ_eq, levelPassageTime_def]
      exact Continuous.tendsto_hittingAfter_Ici (X := fun t ω' ↦ -Y t ω') (ω := ω) (hcY ω).neg
        (fun n ↦ neg_nonpos.mpr (by dsimp [aₙ]; positivity))
        (by simpa [aₙ, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
    have hτ_dn_le (n : ℕ) (ω : Ω) : τ_dn n ω ≤ ζ ω := by
      rw [hζ_eq, levelPassageTime_def]
      exact Function.hittingAfter_set_antitone _ 0
        (Ici_subset_Ici.mpr (neg_nonpos.mpr (by dsimp [aₙ]; positivity)))
    have hτ_dn_lt {n : ℕ} (hn : N₀ ≤ n) {ω : Ω} (hfin : ζ ω < ⊤) : τ_dn n ω < ζ ω := by
      refine lt_of_le_of_ne (hτ_dn_le n ω) fun heq ↦ ?_
      have h1 := (levelPassageTime_spec_of_lt_top (hcY ω).neg (by rw [hY0 ω]; linarith)
        (hζ_eq ▸ hfin)).1
      have h2 := (levelPassageTime_spec_of_lt_top (hcY ω).neg
        (by rw [hY0 ω]; linarith [ha_lt n hn]) (heq.trans_lt hfin)).1
      rw [← hζ_eq] at h1
      change -Y ((ζ ω).untopD 0) ω = 0 at h1
      change -Y ((τ_dn n ω).untopD 0) ω = -aₙ n at h2
      rw [heq] at h2; linarith [show 0 < aₙ n by dsimp [aₙ]; positivity]
    have hτ_up_gt (ω : Ω) (r : ℝ≥0) : ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < τ_up n ω := by
      obtain ⟨N, hN⟩ := exists_nat_gt (processRunningMax Y r ω)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [← not_le, levelPassageTime_le_iff_le_processRunningMax (hcY ω) r (bₙ n)]
      exact not_le_of_gt (hN.trans_le (by dsimp [bₙ]; exact_mod_cast Nat.le_add_right_of_le hn))
    have hlim_A : Tendsto (fun n ↦ ∫ ω, Real.exp (-lam * (sₙ n t ω : ℝ)) *
          v₀ (Y (sₙ n t ω) ω) ∂P) atTop
        (𝓝 (∫ ω, (if (t : WithTop ℝ≥0) < ζ ω then
          Real.exp (-lam * (t : ℝ)) * v₀ (Y t ω) else 0) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M / lam)
        (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ .of_forall fun ω ↦ ?_)
        (integrable_const _) (.of_forall fun ω ↦ ?_)
      · have hsₙ_m : Measurable (sₙ n t) :=
          (WithTop.measurable_untopD 0).comp (measurable_const.min (hτ_meas n))
        exact (((measurable_const.mul (NNReal.continuous_coe.measurable.comp hsₙ_m)).exp).mul
          (hv₀_meas.comp (hY_joint.comp (hsₙ_m.prodMk measurable_id)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hlam.le) (sₙ n t ω).coe_nonneg)
        simpa using mul_le_mul hexp (hv₀_abs _) (abs_nonneg _) zero_le_one
      · by_cases hlt : (t : WithTop ℝ≥0) < ζ ω
        · have hev : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < τ n ω :=
            ((hτ_dn_lim ω).eventually (eventually_gt_nhds hlt)).and (hτ_up_gt ω t) |>.mono
              fun _ hn ↦ lt_min hn.1 hn.2
          refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
          dsimp only [sₙ]; rw [min_eq_left hn.le, WithTop.untopD_coe, ite_eq_left hlt]
        · have hle_ζ : ζ ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt hlt
          rw [ite_eq_right hlt]
          rcases le_or_gt 0 c with hc_nn | hc_neg
          · have htop : ζ ω = ⊤ := affineKillingTime_eq_top_of_nonneg hc_nn σ hu W ω
            rw [htop] at hle_ζ; exact absurd hle_ζ (not_le_of_gt (WithTop.coe_lt_top t))
          · have hlim_v0 : Tendsto (fun n : ℕ ↦ v₀ (aₙ n)) atTop (𝓝 0) := by
              have ha_pos : Tendsto aₙ atTop (𝓝[>] 0) := tendsto_inf.mpr
                ⟨by simpa only [aₙ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
                  tendsto_principal.mpr (.of_forall fun n ↦ by
                    change (0 : ℝ) < aₙ n; dsimp only [aₙ]; positivity)⟩
              exact ((tendsto_affineResolventOp_zero_of_neg a c σ lam hσ hlam hc_neg hf_meas_Ioi
                ⟨M, hM_ae⟩).comp ha_pos).congr fun n ↦ by
                dsimp only [Function.comp_def, v₀]; rw [ite_eq_left (by dsimp [aₙ]; positivity)]
            have hev_eq : ∀ᶠ n in atTop, (sₙ n t ω : ℝ) ≥ 0 ∧ Y (sₙ n t ω) ω = aₙ n := by
              filter_upwards [eventually_ge_atTop N₀, hτ_up_gt ω t] with n hn ht_up
              have hdn_le : τ_dn n ω ≤ (t : WithTop ℝ≥0) := (hτ_dn_le n ω).trans hle_ζ
              have hmin_eq : min (t : WithTop ℝ≥0) (τ n ω) = τ_dn n ω := by
                dsimp only [τ]; rw [min_eq_left (hdn_le.trans_lt ht_up).le, min_eq_right hdn_le]
              have hspec := levelPassageTime_spec_of_lt_top (hcY ω).neg
                (show -Y 0 ω ≤ -aₙ n by rw [hY0 ω]; linarith [ha_lt n hn])
                (hdn_le.trans_lt (WithTop.coe_lt_top t))
              refine ⟨NNReal.coe_nonneg _, ?_⟩
              dsimp only [sₙ]; rw [hmin_eq]; linarith [hspec.1]
            refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
              (.of_forall fun _ ↦ norm_nonneg _) (hev_eq.mono fun n hn ↦ ?_)
              (by simpa only [Real.norm_eq_abs, abs_zero] using hlim_v0.abs))
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hn.2]
            have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr hlam.le) hn.1)
            simpa using mul_le_mul_of_nonneg_right hexp (abs_nonneg (v₀ (aₙ n)))
    have hlim_B : Tendsto (fun n ↦ ∫ ω, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
          Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume) ∂P)
        atTop (𝓝 (∫ ω, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω then
          Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume) ∂P)) := by
      have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M * (t : ℝ))
        (eventually_ge_atTop N₀ |>.mono fun n hn ↦ (hint_B_sec n hn t).1.aestronglyMeasurable)
        (eventually_ge_atTop N₀ |>.mono fun n hn ↦ .of_forall fun ω ↦ ?_)
        (integrable_const _) (.of_forall fun ω ↦ ?_)
      · have hnorm := norm_integral_le_of_norm_le_const (μ := nnvolume.restrict (Ioc 0 t)) (C := M)
          (.of_forall fun s ↦ norm_killed_ite_le_const hlam s.coe_nonneg hM_nn fun hst ↦
            hM _ (lt_of_lt_of_le (by positivity) (hτ_mem n hn ω s hst).1))
        simpa [Measure.real_def, nnvolume_Ioc] using hnorm
      · refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
          (eventually_ge_atTop N₀ |>.mono fun n hn ↦ ?_)
          (eventually_ge_atTop N₀ |>.mono fun n hn ↦ .of_forall fun s ↦
            norm_killed_ite_le_const hlam s.coe_nonneg hM_nn fun hst ↦
              hM _ (lt_of_lt_of_le (by positivity) (hτ_mem n hn ω s hst).1))
          (integrable_const _) (.of_forall fun s ↦ ?_)
        · have heq : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then
                Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) =
              fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then
                Real.exp (-lam * (s : ℝ)) * f₀ (Y s ω) else 0 := by
            ext s; by_cases hst : (s : WithTop ℝ≥0) ≤ τ n ω
            · have hpos : 0 < Y s ω := lt_of_lt_of_le (by positivity) (hτ_mem n hn ω s hst).1
              dsimp only [f₀]; rw [ite_eq_left hst, ite_eq_left hst, ite_eq_left hpos]
            · rw [ite_eq_right hst, ite_eq_right hst]
          rw [heq]
          exact ((((measurable_const.mul NNReal.continuous_coe.measurable).exp).mul
            (hf₀_meas.comp (hcY ω).measurable)).ite (measurableSet_le
              (WithTop.measurable_coe.comp measurable_id) measurable_const)
              measurable_const).aestronglyMeasurable
        · by_cases hlt : (s : WithTop ℝ≥0) < ζ ω
          · have hev : ∀ᶠ n in atTop, (s : WithTop ℝ≥0) ≤ τ n ω :=
              (((hτ_dn_lim ω).eventually (eventually_gt_nhds hlt)).and (hτ_up_gt ω s)).mono
                fun _ hn ↦ (lt_min hn.1 hn.2).le
            refine tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ ?_)
            dsimp only; rw [ite_eq_left hn, ite_eq_left hlt]
          · have hle : ζ ω ≤ (s : WithTop ℝ≥0) := le_of_not_gt hlt
            refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
            have hnot : ¬ (s : WithTop ℝ≥0) ≤ τ n ω := not_le_of_gt (((min_le_left _ _).trans_lt
              (hτ_dn_lt hn (hle.trans_lt (WithTop.coe_lt_top s)))).trans_le hle)
            dsimp only; rw [ite_eq_right hnot, ite_eq_right hlt]
    exact tendsto_nhds_unique (hlim_A.add hlim_B) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop N₀).mono fun n hn ↦ (h_fixed_t n hn t).symm))
  obtain ⟨hprod_f₀, hint_sec_f₀, _⟩ :=
    integrable_killed_integrand hW hc h0 hlam hM_nn hf₀_meas hf₀_bdd
  have hlim_t_A : Tendsto (fun n : ℕ ↦ ∫ ω, (if ((n : ℝ≥0) : WithTop ℝ≥0) < ζ ω then
        Real.exp (-lam * ((n : ℝ≥0) : ℝ)) * v₀ (Y (n : ℝ≥0) ω) else 0) ∂P) atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P := by simp
    conv_rhs => rw [h0_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M / lam)
      (fun n ↦ (((measurable_const.mul measurable_const).exp).mul
        (hv₀_meas.comp (hmY n))).ite (measurableSet_lt measurable_const hζ_meas)
        measurable_const |>.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦
        norm_killed_ite_le_const hlam (n : ℝ≥0).coe_nonneg (div_nonneg hM_nn hlam.le)
          fun _ ↦ hv₀_abs _)
      (.of_forall fun ω ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
        (f := fun n : ℕ ↦ ‖if ((n : ℝ≥0) : WithTop ℝ≥0) < ζ ω then
          Real.exp (-lam * ((n : ℝ≥0) : ℝ)) * v₀ (Y (n : ℝ≥0) ω) else 0‖)
        (g := fun n : ℕ ↦ Real.exp (-(lam * (n : ℝ))) * (M / lam))
        (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_killed_ite_le (lam := lam) (t := ((n : ℝ≥0) : ℝ))
          (div_nonneg hM_nn hlam.le) fun _ ↦ hv₀_abs _).trans_eq
            (by rw [neg_mul, NNReal.coe_natCast]))
        (by simpa only [Function.comp_def, zero_mul] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop hlam)).mul_const (M / lam))))
  have heq_f₀_Ioc (t : ℝ≥0) (ω : Ω) :
      ∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω then
          Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume =
        ∫ x in Ioc (0 : ℝ) (t : ℝ), (if (x.toNNReal : WithTop ℝ≥0) < ζ ω then
          Real.exp (-lam * x) * f₀ (Y x.toNNReal ω) else 0) := by
    let g : ℝ → ℝ := fun x ↦
      if (x.toNNReal : WithTop ℝ≥0) < ζ ω then Real.exp (-lam * x) * f (Y x.toNNReal ω) else 0
    have hrewrite : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < ζ ω then
          Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) = fun s : ℝ≥0 ↦ g (s : ℝ) :=
      funext fun s ↦ by simp only [g, Real.toNNReal_coe]
    rw [hrewrite, integral_Ioc_nnvolume_eq_intervalIntegral_of_le (show (0 : ℝ≥0) ≤ t from bot_le),
      NNReal.coe_zero, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    dsimp only [g]
    by_cases hlt : (x.toNNReal : WithTop ℝ≥0) < ζ ω
    · have hYpos : 0 < Y x.toNNReal ω := affineDiffusionPath_pos_of_lt_affineKillingTime hlt
      dsimp only [f₀]; rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hYpos]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  have hlim_t_B : Tendsto (fun n : ℕ ↦ ∫ ω, (∫ s in Ioc 0 (n : ℝ≥0),
        (if (s : WithTop ℝ≥0) < ζ ω then
          Real.exp (-lam * (s : ℝ)) * f (Y s ω) else 0) ∂nnvolume) ∂P)
      atTop (𝓝 (∫ ω, (∫ x in Ioi (0 : ℝ), (if (x.toNNReal : WithTop ℝ≥0) < ζ ω then
        Real.exp (-lam * x) * f (Y x.toNNReal ω) else 0)) ∂P)) := by
    simp_rw [heq_f₀_Ioc]
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-lam * x) * M)
      (fun n ↦ ((hprod_f₀.mono_measure (Measure.prod_mono
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)).integral_prod_right
        ).aestronglyMeasurable) (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ ?_)
    · refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        ((hint_sec_f₀ ω).mono_set Ioc_subset_Ioi_self).norm
        (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mono_set Ioc_subset_Ioi_self
          ).mul_const M) measurableSet_Ioc fun x _ ↦ norm_killed_ite_le hM_nn fun h ↦
          hf₀_bdd _ (affineDiffusionPath_pos_of_lt_affineKillingTime h)) |>.trans
        (setIntegral_mono_set ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const M)
          (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le hM_nn)
          (.of_forall Ioc_subset_Ioi_self))
    · have hlim_in := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
        (hint_sec_f₀ ω) tendsto_natCast_atTop_atTop
      simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] at hlim_in
      rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ show
          (if (x.toNNReal : WithTop ℝ≥0) < ζ ω then
            Real.exp (-lam * x) * f₀ (Y x.toNNReal ω) else 0) =
          if (x.toNNReal : WithTop ℝ≥0) < ζ ω then
            Real.exp (-lam * x) * f (Y x.toNNReal ω) else 0 from by
          by_cases hlt : (x.toNNReal : WithTop ℝ≥0) < ζ ω
          · dsimp only [f₀]; rw [ite_eq_left hlt, ite_eq_left hlt,
              ite_eq_left (affineDiffusionPath_pos_of_lt_affineKillingTime hlt)]
          · rw [ite_eq_right hlt, ite_eq_right hlt]] at hlim_in
      exact hlim_in
  have hsum := tendsto_nhds_unique (hlim_t_A.add hlim_t_B)
    (tendsto_const_nhds.congr fun n ↦ (h_all_t (n : ℝ≥0)).symm)
  rw [zero_add] at hsum; simpa only [v₀, ite_eq_left hu] using hsum

private lemma tendsto_killed_and_resolvent_of_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a c σ lam u M : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hu : 0 < u) (hM_nn : 0 ≤ M) {fₙ : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfₙ_meas : ∀ n, Measurable (fₙ n)) (_hf_meas : Measurable f)
    (hfₙ_bdd : ∀ n, ∀ v ∈ Ioi (0 : ℝ), |fₙ n v| ≤ M) (_hf_bdd : ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M)
    (hlim : ∀ v ∈ Ioi (0 : ℝ), Tendsto (fun n ↦ fₙ n v) atTop (𝓝 (f v)))
    (heq : ∀ n,
      ∫ ω, (∫ t in Ioi (0 : ℝ),
        if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
          Real.exp (-lam * t) * fₙ n (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
        else 0) ∂P = affineResolventOp a c σ lam (fₙ n) u) :
    ∫ ω, (∫ t in Ioi (0 : ℝ),
      if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
        Real.exp (-lam * t) * f (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
      else 0) ∂P = affineResolventOp a c σ lam f u := by
  have hLHS : Tendsto (fun n ↦ ∫ ω, (∫ t in Ioi (0 : ℝ),
      if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
        Real.exp (-lam * t) * fₙ n (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
      else 0) ∂P) atTop
      (𝓝 (∫ ω, (∫ t in Ioi (0 : ℝ),
        if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
          Real.exp (-lam * t) * f (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
        else 0) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-lam * x) * M)
      (fun n ↦ (integrable_killed_integrand hW hc h0 hlam hM_nn (hfₙ_meas n)
        (hfₙ_bdd n)).2.2.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on
          ((integrable_killed_integrand hW hc h0 hlam hM_nn (hfₙ_meas n) (hfₙ_bdd n)).2.1 ω).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const M) measurableSet_Ioi
          fun _ _ ↦ norm_killed_ite_le hM_nn fun h ↦
            hfₙ_bdd n _ (affineDiffusionPath_pos_of_lt_affineKillingTime h)))
      (.of_forall fun ω ↦ ?_)
    refine tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-lam * t) * M)
      (fun n ↦ ((integrable_killed_integrand hW hc h0 hlam hM_nn (hfₙ_meas n)
        (hfₙ_bdd n)).2.1 ω).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const M)
      (fun n ↦ .of_forall fun _ ↦ norm_killed_ite_le hM_nn fun h ↦
        hfₙ_bdd n _ (affineDiffusionPath_pos_of_lt_affineKillingTime h)) (.of_forall fun t ↦ ?_)
    by_cases hlt : (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω
    · simp only [ite_eq_left hlt]
      exact (hlim _ (affineDiffusionPath_pos_of_lt_affineKillingTime hlt)).const_mul _
    · simp only [ite_eq_right hlt]; exact tendsto_const_nhds
  have hRHS : Tendsto (fun n ↦ affineResolventOp a c σ lam (fₙ n) u) atTop
      (𝓝 (affineResolventOp a c σ lam f u)) := by
    simp only [affineResolventOp_apply]
    refine tendsto_integral_of_dominated_convergence (fun v ↦ affineGreenKernel a c σ lam u v * M)
      (fun n ↦ ((continuousOn_affineGreenKernel a c σ lam hσ hlam hu).aestronglyMeasurable
        measurableSet_Ioi).mul (hfₙ_meas n).aestronglyMeasurable)
      ((integrableOn_affineGreenKernel a c σ lam hσ hlam hu).mul_const M)
      (fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (affineGreenKernel_nonneg a c σ lam hσ hlam hu hv)]
        exact mul_le_mul_of_nonneg_left (hfₙ_bdd n v hv)
          (affineGreenKernel_nonneg a c σ lam hσ hlam hu hv))
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ (hlim v hv).const_mul _)
  exact tendsto_nhds_unique hLHS (hRHS.congr' (.of_forall fun n ↦ (heq n).symm))

/-- For every bounded Borel-measurable payoff $f$ on $(0, \infty)$ and $\lambda > 0$, the expected
$\lambda$-discounted occupation integral of `affineDiffusionPath` prior to `affineKillingTime`
equals the affine resolvent $K_\lambda[f](u)$. -/
theorem integral_killed_affineDiffusionPath_eq_affineResolventOp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a c σ lam u : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hu : 0 < u) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M) :
    ∫ ω, (∫ t in Ioi (0 : ℝ),
      if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
        Real.exp (-lam * t) * f (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
      else 0) ∂P =
      affineResolventOp a c σ lam f u := by
  let LHS : (ℝ → ℝ) → ℝ := fun g ↦ ∫ ω, (∫ t in Ioi (0 : ℝ),
    if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
      Real.exp (-lam * t) * g (affineDiffusionPath a c σ u (W · ω) t.toNNReal) else 0) ∂P
  let RHS : (ℝ → ℝ) → ℝ := fun g ↦ affineResolventOp a c σ lam g u
  have h_smul (α : ℝ) {g : ℝ → ℝ} :
      LHS (fun x ↦ α * g x) = α * LHS g ∧ RHS (fun x ↦ α * g x) = α * RHS g := by
    refine ⟨?_, ?_⟩
    · dsimp only [LHS]
      have hsec (ω : Ω) : (∫ t in Ioi (0 : ℝ),
            if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
              Real.exp (-lam * t) * (α * g (affineDiffusionPath a c σ u (W · ω) t.toNNReal))
            else 0) =
          α * ∫ t in Ioi (0 : ℝ),
            if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
              Real.exp (-lam * t) * g (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
            else 0 := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by split_ifs <;> ring
      simp_rw [hsec, integral_const_mul]
    · simp only [RHS, affineResolventOp_apply, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have h_add {g₁ g₂ : ℝ → ℝ} (hg₁_m : Measurable g₁) (hg₂_m : Measurable g₂)
      (hg₁_b : ∃ M₁ : ℝ, ∀ v ∈ Ioi (0 : ℝ), |g₁ v| ≤ M₁)
      (hg₂_b : ∃ M₂ : ℝ, ∀ v ∈ Ioi (0 : ℝ), |g₂ v| ≤ M₂) :
      LHS (g₁ + g₂) = LHS g₁ + LHS g₂ ∧ RHS (g₁ + g₂) = RHS g₁ + RHS g₂ := by
    obtain ⟨M₁, hM₁⟩ := hg₁_b; obtain ⟨M₂, hM₂⟩ := hg₂_b
    have hi₁ := integrable_killed_integrand (a := a) (c := c) (σ := σ) (u := u) hW hc h0 hlam
      (le_max_right M₁ 0) hg₁_m fun v hv ↦ (hM₁ v hv).trans (le_max_left _ _)
    have hi₂ := integrable_killed_integrand (a := a) (c := c) (σ := σ) (u := u) hW hc h0 hlam
      (le_max_right M₂ 0) hg₂_m fun v hv ↦ (hM₂ v hv).trans (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · dsimp only [LHS]
      have hsec (ω : Ω) : (∫ t in Ioi (0 : ℝ),
            if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
              Real.exp (-lam * t) * (g₁ + g₂) (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
            else 0) =
          (∫ t in Ioi (0 : ℝ),
            if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
              Real.exp (-lam * t) * g₁ (affineDiffusionPath a c σ u (W · ω) t.toNNReal) else 0) +
          (∫ t in Ioi (0 : ℝ),
            if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
              Real.exp (-lam * t) * g₂ (affineDiffusionPath a c σ u (W · ω) t.toNNReal)
            else 0) := by
        rw [← integral_add (hi₁.2.1 ω) (hi₂.2.1 ω)]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          split_ifs <;> first | (simp only [Pi.add_apply]; ring) | ring
      simp_rw [hsec]; exact integral_add hi₁.2.2 hi₂.2.2
    · have hg₁_G := integrableOn_affineGreenKernel_mul a c σ lam hσ hlam hu
        hg₁_m.aestronglyMeasurable ⟨M₁, (ae_restrict_mem measurableSet_Ioi).mono hM₁⟩
      have hg₂_G := integrableOn_affineGreenKernel_mul a c σ lam hσ hlam hu
        hg₂_m.aestronglyMeasurable ⟨M₂, (ae_restrict_mem measurableSet_Ioi).mono hM₂⟩
      simp only [RHS, affineResolventOp_apply, ← integral_add hg₁_G hg₂_G]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [Pi.add_apply]; ring
  have h_open (U : Set ℝ) (hU : IsOpen U) :
      LHS (U.indicator (fun _ ↦ (1 : ℝ))) = RHS (U.indicator (fun _ ↦ (1 : ℝ))) := by
    by_cases hUu : U = univ
    · subst hUu; simpa only [indicator_univ] using
        integral_killed_affineDiffusionPath_eq_of_continuousOn hW hc h0 hσ hlam hu
          continuousOn_const ⟨1, fun _ _ ↦ by norm_num⟩
    · have hne : Uᶜ.Nonempty := nonempty_compl.mpr hUu
      let gₙ : ℕ → ℝ → ℝ := fun n x ↦ min (1 : ℝ) ((n : ℝ) * Metric.infDist x Uᶜ)
      have hg_bdd (n : ℕ) (x : ℝ) : |gₙ n x| ≤ 1 := by
        have h0 : 0 ≤ (n : ℝ) * Metric.infDist x Uᶜ :=
          mul_nonneg n.cast_nonneg Metric.infDist_nonneg
        rw [abs_of_nonneg (le_min zero_le_one h0)]; exact min_le_left _ _
      refine tendsto_killed_and_resolvent_of_tendsto hW hc h0 hσ hlam hu zero_le_one
        (fun n ↦ (continuous_const.min (continuous_const.mul
          (Metric.continuous_infDist_pt Uᶜ))).measurable)
        (measurable_const.indicator hU.measurableSet) (fun n x _ ↦ hg_bdd n x)
        (fun x _ ↦ by by_cases hx : x ∈ U <;> simp [hx]) (fun x _ ↦ ?_) (fun n ↦ ?_)
      · by_cases hx : x ∈ U
        · have hd : 0 < Metric.infDist x Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
          rw [indicator_of_mem hx]
          exact tendsto_const_nhds.congr' (((tendsto_natCast_atTop_atTop.atTop_mul_const
            hd).eventually (eventually_ge_atTop (1 : ℝ))).mono fun _ hn ↦ (min_eq_left hn).symm)
        · have hz : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
          rw [indicator_of_notMem hx]
          exact tendsto_const_nhds.congr fun n ↦ by
            rw [Pi.mul_apply, hz, mul_zero, min_eq_right zero_le_one]
      · exact integral_killed_affineDiffusionPath_eq_of_continuousOn hW hc h0 hσ hlam hu
          (continuous_const.min (continuous_const.mul
            (Metric.continuous_infDist_pt Uᶜ))).continuousOn ⟨1, fun x _ ↦ hg_bdd n x⟩
  have h_meas_set : ∀ (s : Set ℝ), MeasurableSet s →
      LHS (s.indicator (fun _ ↦ (1 : ℝ))) = RHS (s.indicator (fun _ ↦ (1 : ℝ))) := by
    refine MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq.trans
        TopologicalSpace.isTopologicalBasis_opens.borel_eq_generateFrom)
      (fun _ hs _ ht _ ↦ hs.inter ht) ?_ h_open ?_ ?_
    · simp only [LHS, RHS, indicator_empty, mul_zero, ite_self, integral_zero]
      rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, affineResolventOp_zero, Pi.zero_apply]
    · intro s hs hcs
      let g₂ : ℝ → ℝ := fun x ↦ (-1 : ℝ) * s.indicator (fun _ ↦ (1 : ℝ)) x
      have heq : sᶜ.indicator (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) + g₂ := by
        ext x; by_cases hx : x ∈ s <;> simp [g₂, hx]
      have h1 := h_open univ isOpen_univ; rw [indicator_univ] at h1
      have hsm := h_smul (-1) (g := s.indicator (fun _ ↦ (1 : ℝ)))
      have had := h_add (g₁ := fun _ ↦ (1 : ℝ)) (g₂ := g₂) measurable_const
        (measurable_const.mul (measurable_const.indicator hs))
        ⟨1, fun _ _ ↦ by norm_num⟩ ⟨1, fun x _ ↦ by
          dsimp only [g₂]; rw [abs_mul, abs_neg, abs_one, one_mul]
          by_cases hx : x ∈ s <;> simp [hx]⟩
      rw [heq, had.1, had.2]; dsimp only [g₂]; rw [hsm.1, hsm.2, h1, hcs]
    · intro s hdisj hs_m hcs
      let s_un (n : ℕ) : Set ℝ := ⋃ i ∈ Finset.range n, s i
      have hs_un_m (n : ℕ) : MeasurableSet (s_un n) :=
        Finset.measurableSet_biUnion _ fun i _ ↦ hs_m i
      have hfₙ_eq (n : ℕ) :
          LHS ((s_un n).indicator (fun _ ↦ (1 : ℝ))) =
            RHS ((s_un n).indicator (fun _ ↦ (1 : ℝ))) := by
        induction n with
        | zero =>
          have h0 : s_un 0 = ∅ := by simp [s_un]
          rw [h0, indicator_empty]
          simp only [LHS, RHS, mul_zero, ite_self, integral_zero]
          rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, affineResolventOp_zero, Pi.zero_apply]
        | succ n ih =>
          have hdisj_n : Disjoint (s_un n) (s n) := disjoint_iUnion₂_left.mpr fun i hi ↦
            hdisj (Finset.mem_range.mp hi).ne
          have hadd_f : (s_un (n + 1)).indicator (fun _ ↦ (1 : ℝ)) =
              (s_un n).indicator (fun _ ↦ (1 : ℝ)) + (s n).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x
            have hsu : s_un (n + 1) = s_un n ∪ s n := by
              ext y; simp only [s_un, Finset.mem_range, mem_iUnion, exists_prop, mem_union]
              refine ⟨fun ⟨i, hi, hy⟩ ↦ ?_, fun h ↦ ?_⟩
              · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
                exacts [Or.inl ⟨i, h, hy⟩, Or.inr hy]
              · rcases h with ⟨i, hi, hy⟩ | hy
                exacts [⟨i, Nat.lt_succ_of_lt hi, hy⟩, ⟨n, Nat.lt_succ_self n, hy⟩]
            rw [hsu, indicator_union_of_disjoint hdisj_n]; rfl
          have had := h_add (g₁ := (s_un n).indicator (fun _ ↦ (1 : ℝ)))
            (g₂ := (s n).indicator (fun _ ↦ (1 : ℝ)))
            ((measurable_const (a := (1 : ℝ))).indicator (hs_un_m n))
            ((measurable_const (a := (1 : ℝ))).indicator (hs_m n))
            ⟨1, fun x _ ↦ by by_cases hx : x ∈ s_un n <;> simp [hx]⟩
            ⟨1, fun x _ ↦ by by_cases hx : x ∈ s n <;> simp [hx]⟩
          rw [hadd_f, had.1, had.2, ih, hcs n]
      refine tendsto_killed_and_resolvent_of_tendsto hW hc h0 hσ hlam hu zero_le_one
        (fun n ↦ measurable_const.indicator (hs_un_m n))
        (measurable_const.indicator (MeasurableSet.iUnion hs_m))
        (fun n x _ ↦ by by_cases hx : x ∈ s_un n <;> simp [hx])
        (fun x _ ↦ by by_cases hx : x ∈ ⋃ i, s i <;> simp [hx]) (fun x _ ↦ ?_) hfₙ_eq
      by_cases hx : x ∈ ⋃ i, s i
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
        rw [indicator_of_mem hx]
        exact tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun n hn ↦
          (indicator_of_mem (f := fun _ ↦ (1 : ℝ))
            (mem_biUnion (Finset.mem_range.mpr hn) hxk)).symm)
      · rw [indicator_of_notMem hx]
        exact tendsto_const_nhds.congr fun n ↦
          (indicator_of_notMem (f := fun _ ↦ (1 : ℝ)) fun h ↦ by
            obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp h; exact hx (mem_iUnion.mpr ⟨i, hxi⟩)).symm
  have h_simple (g : SimpleFunc ℝ ℝ) : LHS g = RHS g := by
    refine SimpleFunc.induction ?_ ?_ g
    · intro c s hs
      have hce : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
          fun x ↦ c * s.indicator (fun _ ↦ (1 : ℝ)) x := by
        ext x; by_cases hx : x ∈ s <;> simp [hx]
      have hsm := h_smul c (g := s.indicator (fun _ ↦ (1 : ℝ)))
      rw [hce, hsm.1, hsm.2, h_meas_set s hs]
    · intro g₁ g₂ _ h1 h2
      have hbdd (h : SimpleFunc ℝ ℝ) : ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |h v| ≤ M := by
        obtain ⟨M, _, hM⟩ := h.range.exists_max_image (fun y ↦ |y|) ⟨h 0, h.mem_range_self 0⟩
        exact ⟨|M|, fun v _ ↦ hM _ (h.mem_range_self v)⟩
      have had := h_add g₁.measurable g₂.measurable (hbdd g₁) (hbdd g₂)
      simpa only [FunLike.coe_add] using by rw [had.1, had.2, h1, h2]
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let f₀ : ℝ → ℝ := fun x ↦ if 0 < x then f x else 0
  have hf₀_meas : Measurable f₀ := hf_meas.ite measurableSet_Ioi measurable_const
  have hf₀_mem (x : ℝ) : f₀ x ∈ Icc (-M) M := by
    by_cases hx : 0 < x
    · dsimp only [f₀]; rw [ite_eq_left hx]; exact abs_le.mp ((hM₀ x hx).trans (le_max_left _ _))
    · dsimp only [f₀]; rw [ite_eq_right hx]; exact ⟨neg_nonpos.mpr hM_nn, hM_nn⟩
  let gₙ := SimpleFunc.approxOn f₀ hf₀_meas (Icc (-M) M) 0 ⟨neg_nonpos.mpr hM_nn, hM_nn⟩
  have hf₀_eq : LHS f₀ = RHS f₀ :=
    tendsto_killed_and_resolvent_of_tendsto hW hc h0 hσ hlam hu hM_nn
      (fun n ↦ (gₙ n).measurable) hf₀_meas
      (fun n x _ ↦ abs_le.mpr (mem_Icc.mp (SimpleFunc.approxOn_mem hf₀_meas _ n x)))
      (fun x _ ↦ abs_le.mpr (hf₀_mem x))
      (fun x _ ↦ SimpleFunc.tendsto_approxOn hf₀_meas _ (subset_closure (hf₀_mem x)))
      (fun n ↦ h_simple (gₙ n))
  have hLHS_eq : LHS f = LHS f₀ := integral_congr_ae (.of_forall fun ω ↦
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      by_cases hlt : (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω
      · dsimp only [f₀]; rw [ite_eq_left hlt, ite_eq_left hlt,
          ite_eq_left (affineDiffusionPath_pos_of_lt_affineKillingTime hlt)]
      · rw [ite_eq_right hlt, ite_eq_right hlt])
  have hRHS_eq : RHS f = RHS f₀ := by
    dsimp only [RHS]; rw [affineResolventOp_apply, affineResolventOp_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun v (hv : v ∈ Ioi 0) ↦ by
      dsimp only [f₀]; rw [ite_eq_left (mem_Ioi.mp hv)]
  change LHS f = RHS f
  rw [hLHS_eq, hRHS_eq, hf₀_eq]

end KilledResolvent

/-! ### 4. Exponential stopping survival law and Wiener-space witness -/

section ExponentialStoppingAndWitness

private noncomputable def riemannExpInvSum (a σ : ℝ) (t : ℝ≥0) (n : ℕ) (w : ℝ≥0 → ℝ) : ℝ :=
  ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
    (affineExpFactorPath a σ w (((k : ℝ) / ((n : ℝ) + 1)) * (t : ℝ)).toNNReal)⁻¹

private noncomputable def riemannDiffusionPath (a c σ u : ℝ) (t : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ :=
  affineExpFactorPath a σ w t *
    (u + c * (⨆ m : ℕ, ⨅ k : ℕ, ENNReal.ofReal (riemannExpInvSum a σ t (m + k) w)).toReal)

private lemma measurable_riemannDiffusionPath (a c σ u : ℝ) (t : ℝ≥0) :
    Measurable (riemannDiffusionPath a c σ u t) := by
  have hmE (s : ℝ≥0) : Measurable (fun w : ℝ≥0 → ℝ ↦ affineExpFactorPath a σ w s) := by
    simp_rw [affineExpFactorPath_apply]
    exact (measurable_const.add (measurable_const.mul (measurable_pi_apply s))).exp
  have hmSum (n : ℕ) : Measurable (fun w : ℝ≥0 → ℝ ↦ riemannExpInvSum a σ t n w) :=
    (Finset.measurable_sum _ fun k _ ↦ (hmE _).inv).const_mul _
  exact (hmE t).mul (measurable_const.add ((ENNReal.measurable_toReal.comp
    (Measurable.iSup fun m ↦ Measurable.iInf fun k ↦
      ENNReal.measurable_ofReal.comp (hmSum (m + k)))).const_mul c))

private lemma ennreal_liminf_toReal_eq {u : ℕ → ℝ} {L : ℝ} (hu : ∀ n, 0 ≤ u n)
    (hlim : Tendsto u atTop (𝓝 L)) :
    (⨆ m : ℕ, ⨅ k : ℕ, ENNReal.ofReal (u (m + k))).toReal = L := by
  have hL_nn : 0 ≤ L := ge_of_tendsto hlim (.of_forall hu)
  let S : ℝ≥0∞ := ⨆ m : ℕ, ⨅ k : ℕ, ENNReal.ofReal (u (m + k))
  have h_le : S ≤ ENNReal.ofReal L := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε : ℝ) hε
    refine iSup_le fun m ↦ iInf_le_of_le N ?_
    have hub : u (m + N) ≤ L + (ε : ℝ) := by
      have := (abs_lt.mp (Real.dist_eq _ _ ▸ hN (m + N) (Nat.le_add_left N m))).2; linarith
    exact (ENNReal.ofReal_le_ofReal hub).trans_eq
      (by rw [ENNReal.ofReal_add hL_nn ε.coe_nonneg, ENNReal.ofReal_coe_nnreal])
  have h_ge : ENNReal.ofReal L ≤ S := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε : ℝ) hε
    refine tsub_le_iff_right.mp (le_iSup_of_le N (le_iInf fun k ↦ tsub_le_iff_right.mpr ?_))
    have hlb : L ≤ u (N + k) + (ε : ℝ) := by
      have := (abs_lt.mp (Real.dist_eq _ _ ▸ hN (N + k) (Nat.le_add_right N k))).1; linarith
    exact (ENNReal.ofReal_le_ofReal hlb).trans_eq
      (by rw [ENNReal.ofReal_add (hu _) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal])
  dsimp only [S] at h_le h_ge; rw [le_antisymm h_le h_ge, ENNReal.toReal_ofReal hL_nn]

private lemma riemannDiffusionPath_eq_of_continuous (a c σ u : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (t : ℝ≥0) :
    riemannDiffusionPath a c σ u t w = affineDiffusionPath a c σ u w t := by
  let g : ℝ → ℝ := fun s ↦ (affineExpFactorPath a σ w s.toNNReal)⁻¹
  have hg_cont : Continuous g := ((continuous_affineExpFactorPath a σ hw).comp
    continuous_real_toNNReal).inv₀ fun _ ↦ (affineExpFactorPath_pos _ _ _ _).ne'
  have hlim : Tendsto (fun n ↦ riemannExpInvSum a σ t n w) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), g s)) := by
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · have ht0' : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
      subst ht0'; simp [riemannExpInvSum]
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn) (ε / (2 * (t : ℝ)))
        (div_pos hε (mul_pos two_pos ht_pos))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ_pos ht_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      let h : ℝ := (t : ℝ) / ((n : ℝ) + 1)
      let x : ℕ → ℝ := fun k ↦ ((k : ℝ) / ((n : ℝ) + 1)) * (t : ℝ)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hh_lt : h < δ := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ / (t : ℝ) :=
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
            ).trans_lt hN
        simpa [h, div_eq_mul_inv, mul_comm] using (lt_div_iff₀ ht_pos).mp h1
      have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x)
        (n := n + 1) (f := g) fun k _ ↦ hg_cont.intervalIntegrable _ _
      rw [show x 0 = 0 by simp [x], show x (n + 1) = (t : ℝ) by simp [x, div_self hn1_pos.ne']]
        at hsplit
      have hriem : riemannExpInvSum a σ t n w =
          ∑ k ∈ Finset.range (n + 1), ∫ s in x k..x (k + 1), g (x k) := by
        dsimp [riemannExpInvSum, h]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdx : x (k + 1) - x k = (t : ℝ) / ((n : ℝ) + 1) := by dsimp [x]; push_cast; ring
        rw [intervalIntegral.integral_const, smul_eq_mul, hdx]
      rw [Real.dist_eq, hriem, ← hsplit, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦
        (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hg_cont.intervalIntegrable _ _)).symm, ← Real.norm_eq_abs]
      refine (norm_sum_le _ _).trans_lt ?_
      have hk_bd : ∀ k ∈ Finset.range (n + 1),
          ‖∫ s in x k..x (k + 1), (g (x k) - g s)‖ ≤ (ε / (2 * (t : ℝ))) * h := fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        have hle_k : x k ≤ x (k + 1) := by dsimp [x]; gcongr; exact_mod_cast Nat.le_succ k
        have hk_mem : x k ∈ Icc 0 (t : ℝ) := ⟨by dsimp [x]; positivity, by
          dsimp [x]; exact mul_le_of_le_one_left ht_pos.le
            ((div_le_one hn1_pos).mpr (by exact_mod_cast hk_lt.le))⟩
        have hk1_le : x (k + 1) ≤ (t : ℝ) := by
          dsimp [x]; exact mul_le_of_le_one_left ht_pos.le
            ((div_le_one hn1_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk_lt))
        have hdx_eq : x (k + 1) - x k = h := by dsimp [x, h]; push_cast; ring
        have hdx : |x (k + 1) - x k| = h := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle_k), hdx_eq]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
          (by rw [hdx])
        rw [uIoc_of_le hle_k] at hs
        have hd_s : dist (x k) s < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.1), neg_sub]
          exact (sub_le_sub_right hs.2 _).trans_lt (by rwa [← hdx_eq] at hh_lt)
        exact (hδ _ hk_mem _ ⟨hk_mem.1.trans hs.1.le, hs.2.trans hk1_le⟩ hd_s).le
      calc ∑ k ∈ Finset.range (n + 1), ‖∫ s in x k..x (k + 1), (g (x k) - g s)‖
          ≤ ∑ _ ∈ Finset.range (n + 1), (ε / (2 * (t : ℝ))) * h := Finset.sum_le_sum hk_bd
        _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [h]; field_simp [ht_pos.ne', hn1_pos.ne']; push_cast; ring
        _ < ε := half_lt_self hε
  have hsum_nn (n : ℕ) : 0 ≤ riemannExpInvSum a σ t n w :=
    mul_nonneg (div_nonneg t.coe_nonneg (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ (inv_pos.mpr (affineExpFactorPath_pos _ _ _ _)).le)
  rw [riemannDiffusionPath, ennreal_liminf_toReal_eq hsum_nn hlim, affineDiffusionPath_apply]

/-- For negative drift $c < 0$ and starting point $u > 0$, the probability that
`affineDiffusionPath` survives strictly past an independent rate-$\lambda$ exponential horizon $T$
equals $1 - \psi_\downarrow(u)/\psi_\downarrow(0^+)$. -/
theorem probReal_lt_affineKillingTime_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a c σ lam u : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hc_neg : c < 0) (hu : 0 < u) {T : Ω → ℝ}
    (hT : HasLaw T (expMeasure lam) P) (hTW : IndepFun T (fun ω t ↦ W t ω) P) :
    P.real {ω | 0 < T ω ∧ ((T ω).toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω} =
      1 - affineEigenDown a c σ lam u / affineZeroLimitConst a c σ lam := by
  let Z := riemannDiffusionPath a c σ u
  obtain ⟨τ, hτ_meas, hτ_eq⟩ := exists_measurable_eq_hittingAfter_Ici
    (fun t ↦ (measurable_riemannDiffusionPath a c σ u t).neg) 0
  have hτ_path (ω : Ω) : τ (fun t ↦ W t ω) = affineKillingTime a c σ u W ω := by
    have hcZ : Continuous (fun t ↦ -Z t (fun s ↦ W s ω)) :=
      ((continuous_affineDiffusionPath a c σ u (hc ω)).congr fun t ↦
        (riemannDiffusionPath_eq_of_continuous a c σ u (hc ω) t).symm).neg
    rw [hτ_eq _ hcZ, affineKillingTime_eq_levelPassageTime, levelPassageTime_def]
    dsimp only [Z, Pi.neg_apply]; simp_rw [riemannDiffusionPath_eq_of_continuous a c σ u (hc ω)]
  let S₀_set : Set (ℝ × (ℝ≥0 → ℝ)) := {p | 0 < p.1 ∧ (p.1.toNNReal : WithTop ℝ≥0) < τ p.2}
  have hS₀_meas : MeasurableSet S₀_set :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt
      (WithTop.measurable_coe.comp (continuous_real_toNNReal.measurable.comp measurable_fst))
      (hτ_meas.comp measurable_snd))
  let G : ℝ × (ℝ≥0 → ℝ) → ℝ := fun p ↦ if p ∈ S₀_set then 1 else 0
  have hG_meas : Measurable G := measurable_const.ite hS₀_meas measurable_const
  have hW_meas : Measurable (fun ω t ↦ W t ω) :=
    Measurable.of_eval fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  let T₀ : Ω → ℝ := hT.aemeasurable.mk T
  let Φ₀ : Ω → ℝ × (ℝ≥0 → ℝ) := fun ω ↦ (T₀ ω, fun t ↦ W t ω)
  let Φ : Ω → ℝ × (ℝ≥0 → ℝ) := fun ω ↦ (T ω, fun t ↦ W t ω)
  have hΦ₀_meas : Measurable Φ₀ := hT.aemeasurable.measurable_mk.prodMk hW_meas
  have hae_Φ : Φ =ᵐ[P] Φ₀ := hT.aemeasurable.ae_eq_mk.mono fun ω hω ↦ by
    dsimp only [Φ, Φ₀, T₀]; rw [hω]
  have hS_ae : ({ω | 0 < T ω ∧ ((T ω).toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω} :
      Set Ω) =ᵐ[P] Φ₀ ⁻¹' S₀_set :=
    hae_Φ.mono fun ω hω ↦ by
      have hT_eq : T ω = T₀ ω := congrArg Prod.fst hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₀_set, Φ₀, hT_eq, hτ_path ω]
  have h_real_eq : P.real {ω | 0 < T ω ∧
        ((T ω).toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω} = ∫ ω, G (Φ ω) ∂P := by
    classical
    rw [measureReal_congr hS_ae, ← integral_indicator_one (hS₀_meas.preimage hΦ₀_meas)]
    refine integral_congr_ae (hT.aemeasurable.ae_eq_mk.mono fun ω hω ↦ ?_)
    dsimp only [G, Φ, Φ₀, T₀]; simp only [Set.indicator_apply, Pi.one_apply, mem_preimage, hω]
  let ν : Measure (ℝ≥0 → ℝ) := P.map (fun ω t ↦ W t ω)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hW_meas .univ, preimage_univ, measure_univ]⟩
  have hExp_prob : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hmap_Φ : P.map Φ = (expMeasure lam).prod ν := by
    have hi := (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hW_meas.aemeasurable).mp hTW
    rwa [hT.map_eq] at hi
  have hG_int_prod : Integrable G ((expMeasure lam).prod ν) :=
    (integrable_const (1 : ℝ)).mono' hG_meas.aestronglyMeasurable
      (.of_forall fun p ↦ by dsimp only [G]; split_ifs <;> norm_num)
  have hstep1 : ∫ ω, G (Φ ω) ∂P =
      ∫ t in Ioi (0 : ℝ), (lam * Real.exp (-lam * t)) * ∫ ω, G (t, fun s ↦ W s ω) ∂P := by
    rw [← integral_map (hT.aemeasurable.prodMk hW_meas.aemeasurable)
        hG_meas.aestronglyMeasurable,
      hmap_Φ, integral_prod G hG_int_prod, integral_expMeasure_eq_integral_Ioi hlam]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [ν]
    have hGt : Measurable (fun y : ℝ≥0 → ℝ ↦ G (t, y)) :=
      hG_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hW_meas.aemeasurable hGt.aestronglyMeasurable, smul_eq_mul, neg_mul]
  have hprod_int : Integrable (fun p : ℝ × Ω ↦ lam * (Real.exp (-lam * p.1) *
      G (p.1, fun s ↦ W s p.2))) ((volume.restrict (Ioi 0)).prod P) :=
    (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_prod (integrable_const (1 : ℝ))
      ).const_mul lam).mono' ((((measurable_const.mul measurable_fst).exp).mul
      (hG_meas.comp (measurable_fst.prodMk (hW_meas.comp measurable_snd)))).const_mul lam
      ).aestronglyMeasurable (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam, abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp only [G]; split_ifs
      · simp only [abs_one, le_refl]
      · simp only [abs_zero, mul_zero, mul_one]; exact mul_nonneg hlam.le (Real.exp_pos _).le)
  have hstep2 : ∫ t in Ioi (0 : ℝ), (lam * Real.exp (-lam * t)) * ∫ ω, G (t, fun s ↦ W s ω) ∂P =
      lam * ∫ ω, (∫ t in Ioi (0 : ℝ),
        if (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω then
          Real.exp (-lam * t) * 1 else 0) ∂P := by
    have heq_fub : ∫ t in Ioi (0 : ℝ), (lam * Real.exp (-lam * t)) *
          ∫ ω, G (t, fun s ↦ W s ω) ∂P =
        ∫ t in Ioi (0 : ℝ), ∫ ω, lam * (Real.exp (-lam * t) * G (t, fun s ↦ W s ω)) ∂P :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [← integral_const_mul]; congr 1; ext ω; ring
    rw [heq_fub, ← integral_prod _ hprod_int, integral_prod_symm _ hprod_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : t ∈ Ioi 0) ↦ ?_
    have hiff : ((t, fun s ↦ W s ω) ∈ S₀_set) ↔
        (t.toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω := by
      simp only [S₀_set, mem_ofPred_eq, hτ_path ω, mem_Ioi.mp ht, true_and]
    dsimp only [G]; split_ifs with h1 h2 h2 <;>
      [ring; exact absurd (hiff.mp h1) h2; exact absurd (hiff.mpr h2) h1; ring]
  rw [h_real_eq, hstep1, hstep2,
    integral_killed_affineDiffusionPath_eq_affineResolventOp hW hc h0 hσ hlam hu measurable_const
      ⟨1, fun _ _ ↦ by norm_num⟩,
    affineResolventOp_const_one_of_neg a c σ lam hσ hlam hc_neg hu]
  field_simp [hlam.ne']

/-- Joint non-vacuity witness realizing `integral_killed_affineDiffusionPath_eq_affineResolventOp`
and `probReal_lt_affineKillingTime_eq` on `ℝ × C(ℝ≥0, ℝ)`. -/
theorem exists_killed_affineDiffusion_witness {a c σ lam u : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hc_neg : c < 0) (hu : 0 < u) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (W · ω)) ∧
        (∀ ω, W 0 ω = 0) ∧ HasLaw T (expMeasure lam) P ∧ IndepFun T (fun ω t ↦ W t ω) P ∧
        P.real {ω | 0 < T ω ∧
          ((T ω).toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u W ω} =
          1 - affineEigenDown a c σ lam u / affineZeroLimitConst a c σ lam := by
  have := isProbabilityMeasure_expMeasure hlam
  let P : Measure (ℝ × C(ℝ≥0, ℝ)) := (expMeasure lam).prod canonicalWienerMeasure
  let W : ℝ≥0 → ℝ × C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ ω.2 t - ω.2 0
  let T : ℝ × C(ℝ≥0, ℝ) → ℝ := Prod.fst
  have hW_meas : ∀ t : ℝ≥0, StronglyMeasurable (W t) := fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval 0).comp measurable_snd)).stronglyMeasurable
  let ℱ := Filtration.natural W hW_meas
  have hW0_pre : IsPreBrownianReal (fun t (ω : ℝ × C(ℝ≥0, ℝ)) ↦ ω.2 t) P :=
    ⟨fun I ↦ (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).fun_comp
      measurePreserving_snd.hasLaw⟩
  have hae0 : ∀ᵐ ω ∂P, ω.2 0 = 0 := measurePreserving_snd.quasiMeasurePreserving.ae
    isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero
  have hW_filt : IsFilteredPreBrownianReal ℱ W P := (hW0_pre.congr fun t ↦ hae0.mono
    fun ω hω ↦ by simp [W, hω]).isFilteredPreBrownianReal_natural hW_meas
  have hT : HasLaw T (expMeasure lam) P := measurePreserving_fst.hasLaw
  have hTW : IndepFun T (fun ω t ↦ W t ω) P := indepFun_prod measurable_id
    (Measurable.of_eval fun t ↦ (ContinuousMap.measurable_eval t).sub
      (ContinuousMap.measurable_eval 0))
  exact ⟨ℝ × C(ℝ≥0, ℝ), inferInstance, P, inferInstance, ℱ, W, T, inferInstance, hW_filt,
    fun ω ↦ ω.2.continuous.sub continuous_const, fun ω ↦ sub_self (ω.2 0), hT, hTW,
    probReal_lt_affineKillingTime_eq hW_filt (fun ω ↦ ω.2.continuous.sub continuous_const)
      (fun ω ↦ sub_self (ω.2 0)) hσ hlam hc_neg hu hT hTW⟩

end ExponentialStoppingAndWitness
end ProbabilityTheory
end
end
