/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.OneDimVariance
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Extended-Real Strongly Log-Concave Measures and Covariance Bounds

This file extends the theory of strongly log-concave measures from real-valued potentials on all
of `E` to proper, lower semicontinuous, extended-real strongly convex potentials `V : E → EReal`
(`VariationalAnalysis.IsStronglyConvexWith κ V`) taking the value `+∞` outside a convex effective
domain.

By subtracting the quadratic term and separating the closed convex epigraph of
`H(x) = V(x) - (κ / 2) * ‖x‖ ^ 2` via `TauCeti.exists_affine_le_of_lt`, `V` admits a global
quadratic-plus-affine minorant, ensuring an integrable Gaussian envelope, finite `p`-moments of all
finite orders `p ≠ ∞`, and `L²` identity integrability. Projecting along unit directions via
Prékopa--Leindler marginal preservation and invoking `variance_le_inv_of_logConcave_mul_exp` yields
the conditional and unconditional Brascamp--Lieb directional variance bounds and the Loewner
covariance matrix bound `TauCeti.covMatrix (logConcaveERealMeasure V) ≤ (κ⁻¹ : ℝ) • 1`.

## Main declarations

* `MeasureTheory.erealNegExp`, `MeasureTheory.logConcaveERealPartition`,
  `MeasureTheory.logConcaveERealDensity`, `MeasureTheory.logConcaveERealMeasure`: unnormalized
  density `(EReal.exp (-V x)).toReal`, partition integral `Z`, normalized density `Z⁻¹ * e^{-V}`,
  and associated measure.
* `MeasureTheory.isStronglyConvexWith_ite_iff`,
  `MeasureTheory.convex_setOf_ne_top_of_isStronglyConvexWith`: `ite` domain-restriction bridge and
  convexity of `{x | V x ≠ ⊤}` for `VariationalAnalysis.IsStronglyConvexWith`.
* `MeasureTheory.exists_affine_minorant_of_isStronglyConvexWith`,
  `MeasureTheory.exists_gaussian_envelope_erealNegExp`,
  `MeasureTheory.integrable_erealNegExp`,
  `MeasureTheory.logConcaveERealPartition_pos_of_nonempty_interior`,
  `MeasureTheory.isProbabilityMeasure_logConcaveERealMeasure`,
  `MeasureTheory.hasFiniteMoment_logConcaveERealMeasure`,
  `MeasureTheory.memLp_id_two_logConcaveERealMeasure`: affine minorants, Gaussian decay, partition
  finiteness and positivity, probability law, and finite moments.
* `MeasureTheory.condVariance_inner_le_of_isStronglyConvexWith`: conditional Brascamp--Lieb
  directional variance bound for `V : E → EReal` restricted to a measurable convex set.
* `MeasureTheory.variance_inner_logConcaveERealMeasure_le` and
  `MeasureTheory.covMatrix_logConcaveERealMeasure_le`: unconditional directional variance bound
  and Loewner covariance matrix inequality `Cov ≤ κ⁻¹ • I`.

## References

* Gonzalo Contador, Pedro Pérez-Aros, Emilio Vilches, *Sharp bounds for stochastic proximal and
  projection estimators via radial dominance*, arXiv:2607.08670 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Definitions and Basic Bridges -/

section Definitions

/-- The real-valued unnormalized Gibbs weight `x ↦ (EReal.exp (-V x)).toReal`, which equals
`Real.exp (-(V x).toReal)` where `V x` is finite and `0` where `V x = ⊤` or `V x = ⊥`. -/
def erealNegExp {E : Type*} (V : E → EReal) (x : E) : ℝ :=
  (EReal.exp (-V x)).toReal

/-- Definitional unfolding of `MeasureTheory.erealNegExp`. -/
theorem erealNegExp_def {E : Type*} (V : E → EReal) :
    erealNegExp V = fun x ↦ (EReal.exp (-V x)).toReal :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.erealNegExp`. -/
@[simp, grind =]
theorem erealNegExp_apply {E : Type*} (V : E → EReal) (x : E) :
    erealNegExp V x = (EReal.exp (-V x)).toReal :=
  rfl

/-- `erealNegExp` is everywhere nonnegative. -/
theorem erealNegExp_nonneg {E : Type*} (V : E → EReal) (x : E) : 0 ≤ erealNegExp V x := by
  rw [erealNegExp_apply]; exact ENNReal.toReal_nonneg

/-- On a real-valued potential, `erealNegExp` reduces to `Real.exp (-f x)`. -/
theorem erealNegExp_coe {E : Type*} (f : E → ℝ) (x : E) :
    erealNegExp (fun y ↦ (f y : EReal)) x = Real.exp (-f x) := by
  simp [erealNegExp_apply, ← EReal.coe_neg, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Where `V x = ⊤`, `erealNegExp V x` vanishes. -/
theorem erealNegExp_eq_zero_of_eq_top {E : Type*} {V : E → EReal} {x : E} (hx : V x = ⊤) :
    erealNegExp V x = 0 := by
  simp [erealNegExp_apply, hx]

/-- Where `V x` is finite (`≠ ⊤` and `≠ ⊥`), `erealNegExp V x = Real.exp (-(V x).toReal)`. -/
theorem erealNegExp_eq_exp_neg_toReal {E : Type*} {V : E → EReal} {x : E}
    (htop : V x ≠ ⊤) (hbot : V x ≠ ⊥) :
    erealNegExp V x = Real.exp (-(V x).toReal) := by
  conv_lhs =>
    rw [erealNegExp_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_neg, EReal.exp_coe,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Whenever `V x ≠ ⊥`, `ENNReal.ofReal (erealNegExp V x) = EReal.exp (-V x)`. -/
theorem ofReal_erealNegExp_eq_exp_neg {E : Type*} {V : E → EReal} {x : E} (hbot : V x ≠ ⊥) :
    ENNReal.ofReal (erealNegExp V x) = EReal.exp (-V x) := by
  rcases eq_or_ne (V x) ⊤ with htop | htop
  · simp [htop]
  · rw [erealNegExp_eq_exp_neg_toReal htop hbot]
    lift V x to ℝ using ⟨htop, hbot⟩ with r
    simp [← EReal.coe_neg]

variable {E : Type*} [MeasureSpace E]

/-- The normalizing partition function `Z = ∫ x, erealNegExp V x ∂volume` of an extended-real
potential `V : E → EReal`. -/
def logConcaveERealPartition (V : E → EReal) : ℝ :=
  ∫ x : E, erealNegExp V x ∂volume

/-- Definitional unfolding of `MeasureTheory.logConcaveERealPartition`. -/
theorem logConcaveERealPartition_def (V : E → EReal) :
    logConcaveERealPartition V = ∫ x : E, erealNegExp V x ∂volume :=
  rfl

/-- `logConcaveERealPartition V` is always nonnegative. -/
theorem logConcaveERealPartition_nonneg (V : E → EReal) : 0 ≤ logConcaveERealPartition V := by
  rw [logConcaveERealPartition_def]
  exact integral_nonneg (erealNegExp_nonneg V)

/-- On a real-valued potential, `logConcaveERealPartition` agrees with `logConcavePartition`. -/
@[simp]
theorem logConcaveERealPartition_coe (f : E → ℝ) :
    logConcaveERealPartition (fun x ↦ (f x : EReal)) = logConcavePartition f := by
  rw [logConcaveERealPartition_def, logConcavePartition_def]
  congr 1 with x
  exact erealNegExp_coe f x

/-- The normalized density `(logConcaveERealPartition V)⁻¹ * erealNegExp V x` of an extended-real
potential `V : E → EReal`. -/
def logConcaveERealDensity (V : E → EReal) (x : E) : ℝ :=
  (logConcaveERealPartition V)⁻¹ * erealNegExp V x

/-- Definitional unfolding of `MeasureTheory.logConcaveERealDensity`. -/
theorem logConcaveERealDensity_def (V : E → EReal) :
    logConcaveERealDensity V = fun x ↦ (logConcaveERealPartition V)⁻¹ * erealNegExp V x :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.logConcaveERealDensity`. -/
@[simp, grind =]
theorem logConcaveERealDensity_apply (V : E → EReal) (x : E) :
    logConcaveERealDensity V x = (logConcaveERealPartition V)⁻¹ * erealNegExp V x :=
  rfl

/-- `logConcaveERealDensity V` is everywhere nonnegative. -/
theorem logConcaveERealDensity_nonneg (V : E → EReal) (x : E) :
    0 ≤ logConcaveERealDensity V x := by
  rw [logConcaveERealDensity_apply]
  exact mul_nonneg (inv_nonneg.mpr (logConcaveERealPartition_nonneg V)) (erealNegExp_nonneg V x)

/-- On a real-valued potential, `logConcaveERealDensity` agrees with `logConcaveDensity`. -/
theorem logConcaveERealDensity_coe (f : E → ℝ) (x : E) :
    logConcaveERealDensity (fun y ↦ (f y : EReal)) x = logConcaveDensity f x := by
  rw [logConcaveERealDensity_apply, logConcaveDensity_apply, logConcaveERealPartition_coe,
    erealNegExp_coe]

/-- The probability measure associated with an extended-real potential `V : E → EReal`. -/
def logConcaveERealMeasure (V : E → EReal) : Measure E :=
  volume.withDensity fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x)

/-- Definitional unfolding of `MeasureTheory.logConcaveERealMeasure`. -/
theorem logConcaveERealMeasure_def (V : E → EReal) :
    logConcaveERealMeasure V =
      volume.withDensity fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x) :=
  rfl

/-- On a real-valued potential, `logConcaveERealMeasure` agrees with `logConcaveMeasure`. -/
@[simp]
theorem logConcaveERealMeasure_coe (f : E → ℝ) :
    logConcaveERealMeasure (fun y ↦ (f y : EReal)) = logConcaveMeasure f := by
  rw [logConcaveERealMeasure_def, logConcaveMeasure_def]
  congr 1 with x
  rw [logConcaveERealDensity_coe]

/-- `logConcaveERealMeasure V` is always absolutely continuous with respect to `volume`. -/
theorem logConcaveERealMeasure_absolutelyContinuous_volume (V : E → EReal) :
    logConcaveERealMeasure V ≪ volume :=
  withDensity_absolutelyContinuous volume _

end Definitions

section StrongConvexERealBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real function `f` extended by `⊤` outside `Ω` satisfies
`VariationalAnalysis.IsStronglyConvexWith κ` iff `StrongConvexOn Ω κ f`. -/
theorem isStronglyConvexWith_ite_iff {κ : ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)] {f : E → ℝ} :
    VariationalAnalysis.IsStronglyConvexWith κ
      (fun x ↦ if x ∈ Ω then (f x : EReal) else ⊤) ↔ StrongConvexOn Ω κ f := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff, strongConvexOn_iff_convex,
    TauCeti.convexOn_iff_convex_epigraph_ite]
  congr! 3 with p
  by_cases hp : p.1 ∈ Ω
  · simp only [hp, ↓reduceIte]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  · simp only [hp, ↓reduceIte, EReal.top_sub_coe]

/-- Convexity of the effective domain `{x : E | V x ≠ ⊤}` of any `κ`-strongly convex potential
`V : E → EReal`. -/
theorem convex_setOf_ne_top_of_isStronglyConvexWith {κ : ℝ} {V : E → EReal}
    (hV : VariationalAnalysis.IsStronglyConvexWith κ V) : Convex ℝ {x : E | V x ≠ ⊤} := by
  have heq : {x : E | V x ≠ ⊤} =
      {x : E | V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq, ne_eq]
    rcases eq_or_ne (V x) ⊥ with hbot | hbot
    · rw [hbot, EReal.bot_sub]
    · rcases eq_or_ne (V x) ⊤ with htop | htop
      · rw [htop, EReal.top_sub_coe]
      · lift V x to ℝ using ⟨htop, hbot⟩ with r
        rw [← EReal.coe_sub]
        simp only [EReal.coe_ne_top]
  rw [heq]
  exact TauCeti.convex_setOf_ne_top (VariationalAnalysis.isStronglyConvexWith_iff.mp hV)

end StrongConvexERealBridges

/-! ### Semicontinuity, Affine Minorants, and Gaussian Envelopes -/

section EnvelopeAndMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Subtracting a continuous real-valued function from a lower semicontinuous `EReal`-valued
function preserves lower semicontinuity. -/
private lemma lowerSemicontinuous_sub_continuous_coe {V : E → EReal} {g : E → ℝ}
    (hlsc : LowerSemicontinuous V) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ V x - (g x : EReal)) := by
  intro x y hy
  induction y using EReal.rec with
  | bot =>
    have hx_nbot : ⊥ < V x := by
      rcases eq_or_ne (V x) ⊥ with hbot | hbot
      · exfalso; simp [hbot, EReal.bot_sub] at hy
      · exact bot_lt_iff_ne_bot.mpr hbot
    filter_upwards [hlsc x ⊥ hx_nbot] with x' hx'
    have hnbot' : V x' ≠ ⊥ := bot_lt_iff_ne_bot.mp hx'
    rcases eq_or_ne (V x') ⊤ with htop' | htop'
    · rw [htop', EReal.top_sub_coe]; exact bot_lt_top
    · lift V x' to ℝ using ⟨htop', hnbot'⟩ with v'
      rw [← EReal.coe_sub]; exact EReal.bot_lt_coe _
  | coe r =>
    have hnbot : V x ≠ ⊥ := fun hbot ↦ by simp [hbot, EReal.bot_sub] at hy
    have hlt_rg : ((r + g x : ℝ) : EReal) < V x := by
      rcases eq_or_ne (V x) ⊤ with htop | htop
      · rw [htop]; exact EReal.coe_lt_top _
      · lift V x to ℝ using ⟨htop, hnbot⟩ with v
        rw [← EReal.coe_sub, gt_iff_lt, EReal.coe_lt_coe_iff] at hy
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    set s : ℝ := if V x = ⊤ then r + g x + 1 else (r + g x + (V x).toReal) / 2
    have hlt_s : r + g x < s := by
      by_cases htop : V x = ⊤
      · simp [s, htop]
      · simp only [s, htop, ↓reduceIte]
        have hlt_v : r + g x < (V x).toReal := by
          rw [← EReal.coe_toReal htop hnbot] at hlt_rg
          exact EReal.coe_lt_coe_iff.mp hlt_rg
        linarith
    have hs_lt_Vx : (s : EReal) < V x := by
      by_cases htop : V x = ⊤
      · rw [htop]; exact EReal.coe_lt_top _
      · simp only [s, htop, ↓reduceIte]
        have hlt_v : r + g x < (V x).toReal := by
          rw [← EReal.coe_toReal htop hnbot] at hlt_rg
          exact EReal.coe_lt_coe_iff.mp hlt_rg
        conv_rhs => rw [← EReal.coe_toReal htop hnbot]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    set ε : ℝ := s - (r + g x)
    have hε : 0 < ε := sub_pos.mpr hlt_s
    have hg_nhds : ∀ᶠ x' in 𝓝 x, |g x' - g x| < ε :=
      Metric.tendsto_nhds.mp hg.continuousAt.tendsto ε hε
    filter_upwards [hlsc x (s : EReal) hs_lt_Vx, hg_nhds] with x' hx' hgx'
    have hnbot' : V x' ≠ ⊥ := bot_lt_iff_ne_bot.mp ((EReal.bot_lt_coe s).trans hx')
    rcases eq_or_ne (V x') ⊤ with htop' | htop'
    · rw [htop', EReal.top_sub_coe]; exact EReal.coe_lt_top _
    · lift V x' to ℝ using ⟨htop', hnbot'⟩ with v'
      have hsv' : s < v' := EReal.coe_lt_coe_iff.mp hx'
      have hgx_lt : g x' < g x + ε := by linarith [(abs_lt.mp hgx').2]
      rw [← EReal.coe_sub, gt_iff_lt, EReal.coe_lt_coe_iff]
      dsimp only [ε] at hgx_lt
      linarith
  | top => exact absurd hy not_top_lt

/-- **Quadratic-plus-affine minorant**: if `V : E → EReal` is `κ`-strongly convex, lower
semicontinuous, never equals `⊥`, and takes a finite value at some `x₀`, then there exist
`b : E` and `c : ℝ` such that `⟪b, x⟫ + c + (κ / 2) * ‖x‖ ^ 2 ≤ V x` everywhere on `E`. -/
theorem exists_affine_minorant_of_isStronglyConvexWith [FiniteDimensional ℝ E] {κ : ℝ}
    {V : E → EReal} (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥) (hdom : ∃ x₀ : E, V x₀ ≠ ⊤) :
    ∃ (b : E) (c : ℝ), ∀ x : E,
      ((⟪b, x⟫ + c + (κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) ≤ V x := by
  obtain ⟨x₀, hx₀⟩ := hdom
  set H : E → EReal := fun x ↦ V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hH_conv : Convex ℝ {p : E × ℝ | H p.1 ≤ p.2} :=
    VariationalAnalysis.isStronglyConvexWith_iff.mp hV
  have hH_lsc : LowerSemicontinuous H :=
    lowerSemicontinuous_sub_continuous_coe hlsc (continuous_const.mul (continuous_norm.pow 2))
  have hH_bot : ∀ x : E, H x ≠ ⊥ := fun x ↦ by
    rcases eq_or_ne (V x) ⊤ with htop | htop
    · dsimp only [H]; rw [htop, EReal.top_sub_coe]; simp
    · dsimp only [H]
      rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hH_x₀_top : H x₀ ≠ ⊤ := by
    dsimp only [H]
    rw [← EReal.coe_toReal hx₀ (hbot x₀), ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hlt : (((H x₀).toReal - 1 : ℝ) : EReal) < H x₀ := by
    rw [← EReal.coe_toReal hH_x₀_top (hH_bot x₀)]
    exact EReal.coe_lt_coe_iff.mpr (sub_one_lt _)
  obtain ⟨ℓ, c, hle, _⟩ := TauCeti.exists_affine_le_of_lt hH_conv hH_lsc hH_bot hlt
  set b : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  refine ⟨b, c, fun x ↦ ?_⟩
  have hℓb : ℓ x = ⟪b, x⟫ := by simp [b]
  rcases eq_or_ne (V x) ⊤ with htop | htop
  · rw [htop]; exact le_top
  · have hle_x := hle x
    dsimp only [H] at hle_x
    rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_sub, EReal.coe_le_coe_iff, hℓb] at hle_x
    conv_rhs => rw [← EReal.coe_toReal htop (hbot x)]
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Completing the square: `a * t ≤ (c / 4) * t ^ 2 + a ^ 2 / c` for `c > 0`. -/
private lemma linear_le_quarter_sq_add_div {c a t : ℝ} (hc : 0 < c) :
    a * t ≤ (c / 4) * t ^ 2 + a ^ 2 / c := by
  have hsq : 0 ≤ (Real.sqrt (c / 4) * t - a / Real.sqrt c) ^ 2 := sq_nonneg _
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : 2 * Real.sqrt (c / 4) = Real.sqrt c := by
    rw [Real.sqrt_div hc.le, h4]; ring
  have hsub : (Real.sqrt (c / 4) * t - a / Real.sqrt c) ^ 2 =
      (c / 4) * t ^ 2 - a * t + a ^ 2 / c := by
    rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hc.le]
    have hcross : 2 * (Real.sqrt (c / 4) * t) * (a / Real.sqrt c) = a * t := by
      calc 2 * (Real.sqrt (c / 4) * t) * (a / Real.sqrt c)
          = (2 * Real.sqrt (c / 4)) / Real.sqrt c * (a * t) := by ring
        _ = (Real.sqrt c / Real.sqrt c) * (a * t) := by rw [h2]
        _ = a * t := by rw [div_self (Real.sqrt_pos.mpr hc).ne', one_mul]
    linarith
  linarith

/-- Centered and origin-centered Gaussian envelope for `erealNegExp V` when `0 < κ`. -/
theorem exists_gaussian_envelope_erealNegExp [FiniteDimensional ℝ E]
    {κ : ℝ} {V : E → EReal} (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥) (hdom : ∃ x₀ : E, V x₀ ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, erealNegExp V x ≤ C * Real.exp (-(κ / 4) * ‖x‖ ^ 2) := by
  obtain ⟨b, c, hmin⟩ := exists_affine_minorant_of_isStronglyConvexWith hV hlsc hbot hdom
  refine ⟨Real.exp (‖b‖ ^ 2 / κ - c), Real.exp_pos _, fun x ↦ ?_⟩
  rcases eq_or_ne (V x) ⊤ with htop | htop
  · rw [erealNegExp_eq_zero_of_eq_top htop]
    positivity
  · rw [erealNegExp_eq_exp_neg_toReal htop (hbot x), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hV_lb : ⟪b, x⟫ + c + (κ / 2) * ‖x‖ ^ 2 ≤ (V x).toReal := by
      have h1 := hmin x
      rw [← EReal.coe_toReal htop (hbot x), EReal.coe_le_coe_iff] at h1
      exact h1
    have hcs : -(‖b‖ * ‖x‖) ≤ ⟪b, x⟫ := by
      linarith [abs_le.mp (abs_real_inner_le_norm b x)]
    have hcomp := linear_le_quarter_sq_add_div hκ (a := ‖b‖) (t := ‖x‖)
    linarith

variable [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
/-- Lower semicontinuous `V : E → EReal` makes `erealNegExp V` measurable. -/
private lemma measurable_erealNegExp_of_lsc {V : E → EReal}
    (hlsc : LowerSemicontinuous V) : Measurable (erealNegExp V) := by
  have hneg : Measurable (fun x ↦ -V x) := continuous_neg.measurable.comp hlsc.measurable
  have hexp : Measurable (fun x ↦ EReal.exp (-V x)) :=
    (EReal.exp_monotone.measurable).comp hneg
  exact hexp.ennreal_toReal

private lemma integrable_rexp_neg_mul_norm_sq_local [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc : StrongConvexOn Set.univ (2 * b) (fun x : E ↦ b * ‖x‖ ^ 2) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have heq : (fun x : E ↦ b * ‖x‖ ^ 2 - 2 * b / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; ring
    rw [heq]; exact convexOn_const 0 convex_univ
  simpa [neg_mul] using hc.integrable_exp_neg (by positivity)

private lemma integrable_norm_rpow_mul_rexp_neg_sq [FiniteDimensional ℝ E] {b r : ℝ} (hb : 0 < b)
    (hr : 0 ≤ r) :
    Integrable (fun x : E ↦ ‖x‖ ^ r * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hb2 : 0 < b / 2 := half_pos hb
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ^ r * Real.exp (-(b / 2) * t ^ 2) ≤ C := by
    have htend : Tendsto (fun t : ℝ ↦ t ^ r * Real.exp (-(b / 2) * t ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (r / 2) * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          isLittleO_rpow_exp_atTop (r / 2) |>.tendsto_div_nhds_zero
      have h2 : Tendsto (fun t : ℝ ↦ (b / 2) * t ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hb2
      have hcomp := (h1.comp h2).const_mul ((b / 2) ^ (-(r / 2)))
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply]
      rw [Real.mul_rpow hb2.le (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      have hexp : (2 : ℕ) * (r / 2) = r := by push_cast; ring
      rw [hexp, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hb2, neg_add_cancel, Real.rpow_zero,
        one_mul, neg_mul]
    obtain ⟨M, hM⟩ := (htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
    have hcont_Icc : ContinuousOn (fun t : ℝ ↦ t ^ r * Real.exp (-(b / 2) * t ^ 2))
        (Icc 0 (max M 0)) := by
      refine ContinuousOn.mul ?_ (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).continuousOn
      exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max M 0)).bddAbove_image hcont_Icc
    refine ⟨max B 1, fun t ht ↦ ?_⟩
    by_cases htm : t ≤ max M 0
    · exact (hB (mem_image_of_mem _ ⟨ht, htm⟩)).trans (le_max_left _ _)
    · have hge : M ≤ t := (le_max_left M 0).trans (not_le.mp htm).le
      have hball := hM t hge
      rw [Real.dist_eq, sub_zero] at hball
      exact ((le_abs_self _).trans hball.le).trans (le_max_right _ _)
  have hint_g : Integrable (fun x : E ↦ C * Real.exp (-(b / 2) * ‖x‖ ^ 2)) volume :=
    (integrable_rexp_neg_mul_norm_sq_local hb2).const_mul C
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ r * Real.exp (-b * ‖x‖ ^ 2)) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hr).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  refine hint_g.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ r * Real.exp (-b * ‖x‖ ^ 2) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) r) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hsplit : Real.exp (-b * ‖x‖ ^ 2) =
      Real.exp (-(b / 2) * ‖x‖ ^ 2) * Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC ‖x‖ (norm_nonneg x)) (Real.exp_pos _).le

/-- Any proper, lower semicontinuous, `κ`-strongly convex potential `V : E → EReal` (`0 < κ`) has
integrable `erealNegExp V`. -/
theorem integrable_erealNegExp [FiniteDimensional ℝ E] {κ : ℝ} {V : E → EReal}
    (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V) (hlsc : LowerSemicontinuous V)
    (hbot : ∀ x, V x ≠ ⊥) (hdom : ∃ x₀ : E, V x₀ ≠ ⊤) :
    Integrable (erealNegExp V) volume := by
  obtain ⟨C, _, hbound⟩ := exists_gaussian_envelope_erealNegExp hκ hV hlsc hbot hdom
  refine ((integrable_rexp_neg_mul_norm_sq_local (E := E) (by positivity : 0 < κ / 4)).const_mul
    C).mono' (measurable_erealNegExp_of_lsc hlsc).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (erealNegExp_nonneg V x)]
  exact hbound x

/-- The Lebesgue `lintegral` of `EReal.exp (-V x)` equals `ENNReal.ofReal` of
`logConcaveERealPartition V` whenever `V` never equals `⊥`. -/
theorem ofReal_logConcaveERealPartition_eq_lintegral [FiniteDimensional ℝ E] {κ : ℝ}
    {V : E → EReal} (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥) (hdom : ∃ x₀ : E, V x₀ ≠ ⊤) :
    ENNReal.ofReal (logConcaveERealPartition V) = ∫⁻ x : E, EReal.exp (-V x) ∂volume := by
  rw [logConcaveERealPartition_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_erealNegExp hκ hV hlsc hbot hdom) (.of_forall (erealNegExp_nonneg V))]
  refine lintegral_congr fun x ↦ ofReal_erealNegExp_eq_exp_neg (hbot x)

/-- Consequently, `∫⁻ x, EReal.exp (-V x) ∂volume < ∞` for any proper, lsc, `κ`-strongly convex
potential (`0 < κ`). -/
theorem lintegral_exp_neg_lt_top [FiniteDimensional ℝ E] {κ : ℝ}
    {V : E → EReal} (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥) (hdom : ∃ x₀ : E, V x₀ ≠ ⊤) :
    ∫⁻ x : E, EReal.exp (-V x) ∂volume < ∞ := by
  rw [← ofReal_logConcaveERealPartition_eq_lintegral hκ hV hlsc hbot hdom]
  exact ENNReal.ofReal_lt_top

/-- If `0 < logConcaveERealPartition V`, then the effective domain `{x | V x ≠ ⊤}` is nonempty. -/
theorem exists_ne_top_of_partition_pos [FiniteDimensional ℝ E] {V : E → EReal}
    (hZ : 0 < logConcaveERealPartition V) : ∃ x₀ : E, V x₀ ≠ ⊤ := by
  by_contra h
  push Not at h
  have hzero : ∀ x : E, erealNegExp V x = 0 := fun x ↦ erealNegExp_eq_zero_of_eq_top (h x)
  simp only [logConcaveERealPartition_def, hzero, integral_zero] at hZ
  exact lt_irrefl 0 hZ

/-- Positivity of `logConcaveERealPartition V` whenever the effective domain has nonempty
interior. -/
theorem logConcaveERealPartition_pos_of_nonempty_interior
    [FiniteDimensional ℝ E] {κ : ℝ} {V : E → EReal} (hκ : 0 < κ)
    (hV : VariationalAnalysis.IsStronglyConvexWith κ V) (hlsc : LowerSemicontinuous V)
    (hbot : ∀ x, V x ≠ ⊥) (hint : (interior {x : E | V x ≠ ⊤}).Nonempty) :
    0 < logConcaveERealPartition V := by
  obtain ⟨x₀, hx₀⟩ := hint
  have hdom : ∃ z : E, V z ≠ ⊤ := ⟨x₀, interior_subset hx₀⟩
  set D : Set E := {x : E | V x ≠ ⊤}
  set H : E → EReal := fun x ↦ V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hH_bot : ∀ x : E, H x ≠ ⊥ := fun x ↦ by
    rcases eq_or_ne (V x) ⊤ with htop | htop
    · dsimp only [H]; rw [htop, EReal.top_sub_coe]; simp
    · dsimp only [H]
      rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hconv_H : ConvexOn ℝ D (fun x ↦ (V x).toReal - (κ / 2) * ‖x‖ ^ 2) := by
    have h1 := TauCeti.convexOn_toReal (f := H)
      (VariationalAnalysis.isStronglyConvexWith_iff.mp hV) hH_bot
    have heq_dom : {x : E | H x ≠ ⊤} = D := by
      ext x
      simp only [Set.mem_ofPred_eq, ne_eq, D]
      rcases eq_or_ne (V x) ⊤ with htop | htop
      · dsimp only [H]; rw [htop, EReal.top_sub_coe]
      · dsimp only [H]
        rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_sub]
        simp only [EReal.coe_ne_top]
    rw [heq_dom] at h1
    refine ⟨h1.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1' := h1.2 hx hy ha hb hab
    have htoReal (z : E) (hz : z ∈ D) :
        (H z).toReal = (V z).toReal - (κ / 2) * ‖z‖ ^ 2 := by
      dsimp only [H]
      conv_lhs => rw [← EReal.coe_toReal hz (hbot z), ← EReal.coe_sub, EReal.toReal_coe]
    dsimp only at h1' ⊢
    rw [htoReal x hx, htoReal y hy, htoReal (a • x + b • y) (h1.1 hx hy ha hb hab)] at h1'
    exact h1'
  have hcont_V : ContinuousOn (fun x ↦ (V x).toReal) (interior D) := by
    have hcont_H := ConvexOn.continuousOn_interior hconv_H
    have hquad : ContinuousOn (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) (interior D) :=
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn
    convert hcont_H.add hquad using 2 with x
    dsimp; ring
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hcball : Metric.closedBall x₀ (r / 2) ⊆ interior D :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (r / 2)).bddAbove_image (hcont_V.mono hcball)
  set B : Set E := Metric.closedBall x₀ (r / 2)
  have hB_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x₀ (half_pos hr)).ne'
      (isCompact_closedBall x₀ (r / 2)).measure_lt_top.ne
  have hle_B : ∀ x ∈ B, Real.exp (-M) ≤ erealNegExp V x := fun x hx ↦ by
    have hxD : x ∈ D := interior_subset (hcball hx)
    rw [erealNegExp_eq_exp_neg_toReal hxD (hbot x)]
    exact Real.exp_le_exp.mpr (neg_le_neg (hM (mem_image_of_mem _ hx)))
  have hconst_int : IntegrableOn (fun _ : E ↦ Real.exp (-M)) B volume :=
    integrableOn_const (hs := (isCompact_closedBall x₀ (r / 2)).measure_lt_top.ne)
  have hint_V : IntegrableOn (erealNegExp V) B volume :=
    (integrable_erealNegExp hκ hV hlsc hbot hdom).integrableOn
  have hmono_int : ∫ x in B, Real.exp (-M) ∂volume ≤ ∫ x in B, erealNegExp V x ∂volume :=
    setIntegral_mono_on hconst_int hint_V measurableSet_closedBall hle_B
  have hset_le : ∫ x in B, erealNegExp V x ∂volume ≤ logConcaveERealPartition V := by
    rw [logConcaveERealPartition_def]
    exact setIntegral_le_integral (integrable_erealNegExp hκ hV hlsc hbot hdom)
      (.of_forall (erealNegExp_nonneg V))
  have hleft_pos : 0 < ∫ x in B, Real.exp (-M) ∂volume := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos hB_pos (Real.exp_pos (-M))
  exact hleft_pos.trans_le (hmono_int.trans hset_le)

/-- `logConcaveERealMeasure V` is a probability measure whenever
`0 < logConcaveERealPartition V`. -/
theorem isProbabilityMeasure_logConcaveERealMeasure [FiniteDimensional ℝ E]
    {κ : ℝ} {V : E → EReal} (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥)
    (hZ : 0 < logConcaveERealPartition V) :
    IsProbabilityMeasure (logConcaveERealMeasure V) := by
  have hdom := exists_ne_top_of_partition_pos hZ
  have hint : Integrable (logConcaveERealDensity V) volume := by
    rw [logConcaveERealDensity_def]
    exact (integrable_erealNegExp hκ hV hlsc hbot hdom).const_mul _
  refine ⟨?_⟩
  rw [logConcaveERealMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (logConcaveERealDensity_nonneg V))]
  simp only [logConcaveERealDensity_apply, integral_const_mul]
  rw [← logConcaveERealPartition_def, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- `logConcaveERealMeasure V` has finite `p`-moment for every finite exponent `p ≠ ∞`. -/
theorem hasFiniteMoment_logConcaveERealMeasure [FiniteDimensional ℝ E]
    {κ : ℝ} {V : E → EReal} (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥)
    (hZ : 0 < logConcaveERealPartition V) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    TauCeti.HasFiniteMoment p (logConcaveERealMeasure V) := by
  have hdom := exists_ne_top_of_partition_pos hZ
  have : IsProbabilityMeasure (logConcaveERealMeasure V) :=
    isProbabilityMeasure_logConcaveERealMeasure hκ hV hlsc hbot hZ
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    exact memLp_zero_iff.mpr
      ⟨(continuous_const.edist continuous_id).measurable.aestronglyMeasurable, measure_lt_top _ _⟩
  · obtain ⟨C, _, hbound⟩ := exists_gaussian_envelope_erealNegExp hκ hV hlsc hbot hdom
    have hmeas : AEStronglyMeasurable (fun y : E ↦ edist (0 : E) y)
        (logConcaveERealMeasure V) :=
      (continuous_const.edist continuous_id').measurable.aestronglyMeasurable
    have hdens_meas : Measurable (fun x : E ↦ ENNReal.ofReal (logConcaveERealDensity V x)) := by
      have heq : logConcaveERealDensity V =
          fun x ↦ (logConcaveERealPartition V)⁻¹ * erealNegExp V x :=
        logConcaveERealDensity_def V
      rw [heq]
      exact (measurable_const.mul (measurable_erealNegExp_of_lsc hlsc)).ennreal_ofReal
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_eLpNorm' hp0 hp hmeas,
      eLpNorm'_eq_lintegral_eNorm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    rw [logConcaveERealMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hdens_meas
      (((continuous_const.edist continuous_id').measurable.eNorm).pow_const p.toReal)]
    set C' : ℝ := (logConcaveERealPartition V)⁻¹ * C
    have hdom_fn : ∀ x : E,
        ENNReal.ofReal (logConcaveERealDensity V x) * ‖edist (0 : E) x‖ₑ ^ p.toReal ≤
          ENNReal.ofReal (C' * (‖x‖ ^ p.toReal * Real.exp (-(κ / 4) * ‖x‖ ^ 2))) := by
      intro x
      have hed : ‖edist (0 : E) x‖ₑ = ENNReal.ofReal ‖x‖ := by
        rw [eNorm_eq_self, edist_zero_left, ← eNorm_eq_nnNorm, ofReal_norm]
      rw [hed, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (logConcaveERealDensity_nonneg V x)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [logConcaveERealDensity_apply]
      have h1 : (logConcaveERealPartition V)⁻¹ * erealNegExp V x ≤
          C' * Real.exp (-(κ / 4) * ‖x‖ ^ 2) := by
        rw [show C' = (logConcaveERealPartition V)⁻¹ * C from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hZ.le)
      calc (logConcaveERealPartition V)⁻¹ * erealNegExp V x * ‖x‖ ^ p.toReal
          ≤ C' * Real.exp (-(κ / 4) * ‖x‖ ^ 2) * ‖x‖ ^ p.toReal :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg x) _)
        _ = C' * (‖x‖ ^ p.toReal * Real.exp (-(κ / 4) * ‖x‖ ^ 2)) := by ring
    refine (lintegral_mono hdom_fn).trans_lt ?_
    have hint_norm : Integrable (fun x : E ↦
        C' * (‖x‖ ^ p.toReal * Real.exp (-(κ / 4) * ‖x‖ ^ 2))) volume :=
      (integrable_norm_rpow_mul_rexp_neg_sq (by positivity : 0 < κ / 4)
        ENNReal.toReal_nonneg).const_mul C'
    rw [← ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun x ↦ by
      have hC' : 0 ≤ C' := by positivity
      positivity)]
    exact ENNReal.ofReal_lt_top

/-- The identity map belongs to `L²(logConcaveERealMeasure V)` for every proper, lsc, `κ`-strongly
convex potential (`0 < κ`) with `0 < logConcaveERealPartition V`. -/
theorem memLp_id_two_logConcaveERealMeasure [FiniteDimensional ℝ E]
    {κ : ℝ} {V : E → EReal} (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥)
    (hZ : 0 < logConcaveERealPartition V) :
    MemLp (id : E → E) 2 (logConcaveERealMeasure V) := by
  have : IsProbabilityMeasure (logConcaveERealMeasure V) :=
    isProbabilityMeasure_logConcaveERealMeasure hκ hV hlsc hbot hZ
  exact (hasFiniteMoment_logConcaveERealMeasure hκ hV hlsc hbot hZ
    ENNReal.ofNat_ne_top).memLp_id

end EnvelopeAndMoments

/-! ### Multivariate Extended-Real Brascamp--Lieb Inequalities -/

section Multivariate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Log-concavity of `x ↦ EReal.exp (-H x)` when `H` has convex real epigraph and avoids `⊥`. -/
private lemma logConcave_ereal_exp_neg {H : E → EReal}
    (hH_conv : Convex ℝ {p : E × ℝ | H p.1 ≤ p.2}) (hH_bot : ∀ x : E, H x ≠ ⊥) :
    TauCeti.LogConcave (fun x : E ↦ EReal.exp (-H x)) := by
  refine TauCeti.logConcave_def.mpr fun x₁ x₂ a b ha hb hab ↦ ?_
  rcases eq_or_ne (H x₁) ⊤ with hx₁ | hx₁
  · simp only [hx₁, EReal.neg_top, EReal.exp_bot]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · simp [ENNReal.zero_rpow_of_pos ha_pos]
  rcases eq_or_ne (H x₂) ⊤ with hx₂ | hx₂
  · simp only [hx₂, EReal.neg_top, EReal.exp_bot]
    rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · simp [ENNReal.zero_rpow_of_pos hb_pos]
  have hconv_le := TauCeti.le_coe_of_convex_epigraph hH_conv hx₁ hx₂ ha hb hab
  have hneg_le : ((-(a * (H x₁).toReal + b * (H x₂).toReal) : ℝ) : EReal) ≤
      -H (a • x₁ + b • x₂) := by
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.mpr hconv_le
  have hexp_le := EReal.exp_monotone hneg_le
  have hLHS : (EReal.exp (-H x₁)) ^ a * (EReal.exp (-H x₂)) ^ b =
      EReal.exp ((-(a * (H x₁).toReal + b * (H x₂).toReal) : ℝ) : EReal) := by
    set r₁ := (H x₁).toReal
    set r₂ := (H x₂).toReal
    have hx₁_eq : H x₁ = (r₁ : EReal) := (EReal.coe_toReal hx₁ (hH_bot x₁)).symm
    have hx₂_eq : H x₂ = (r₂ : EReal) := (EReal.coe_toReal hx₂ (hH_bot x₂)).symm
    rw [hx₁_eq, hx₂_eq, ← EReal.coe_neg, ← EReal.coe_neg, EReal.exp_coe, EReal.exp_coe,
      EReal.exp_coe, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← Real.exp_mul, ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  exact hLHS.trans_le hexp_le

/-- Slice finiteness on `(ℝ ∙ e)ᗮ` for the extended-real Prékopa--Leindler kernel. -/
private lemma lintegral_slice_ereal_lt_top {κ : ℝ} {V : E → EReal} {e : E} {P : Set E}
    (hκ : 0 < κ) (he : ‖e‖ = 1) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥) (hdom : ∃ x₀ : E, V x₀ ≠ ⊤) (t : ℝ) :
    ∫⁻ y : (ℝ ∙ e)ᗮ,
      P.indicator (fun x : E ↦
        EReal.exp (-(V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)))) ((y : E) + t • e) *
        ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) ∂volume <
      (∞ : ℝ≥0∞) := by
  obtain ⟨b, c, hmin⟩ := exists_affine_minorant_of_isStronglyConvexWith hV hlsc hbot hdom
  set H : E → EReal := fun x ↦ V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hF_le : ∀ y : (ℝ ∙ e)ᗮ,
      P.indicator (fun x : E ↦ EReal.exp (-H x)) ((y : E) + t • e) *
        ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (‖b‖ * |t| - c) *
        Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2 + ‖b‖ * ‖(y : E)‖)) := by
    intro y
    set x := (y : E) + t • e
    have hH_lb : ((⟪b, x⟫ + c : ℝ) : EReal) ≤ H x := by
      rcases eq_or_ne (V x) ⊤ with htop | htop
      · dsimp only [H]; rw [htop, EReal.top_sub_coe]; exact le_top
      · have h1 := hmin x
        rw [← EReal.coe_toReal htop (hbot x), EReal.coe_le_coe_iff] at h1
        dsimp only [H]
        rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    have hexp_le : EReal.exp (-H x) ≤ ENNReal.ofReal (Real.exp (-(⟪b, x⟫ + c))) := by
      simpa only [← EReal.coe_neg, EReal.exp_coe] using
        EReal.exp_monotone (EReal.neg_le_neg_iff.mpr hH_lb)
    have hind_le : P.indicator (fun z : E ↦ EReal.exp (-H z)) x ≤
        ENNReal.ofReal (Real.exp (-(⟪b, x⟫ + c))) := by
      by_cases hxP : x ∈ P
      · simpa [hxP] using hexp_le
      · simp [hxP]
    calc P.indicator (fun z : E ↦ EReal.exp (-H z)) x *
          ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2))
        ≤ ENNReal.ofReal (Real.exp (-(⟪b, x⟫ + c))) *
            ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) := by gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hbx : -(⟪b, x⟫) ≤ ‖b‖ * (‖(y : E)‖ + |t|) := by
          have h1 : -(⟪b, x⟫) ≤ ‖b‖ * ‖x‖ := by
            linarith [abs_le.mp (abs_real_inner_le_norm b x)]
          have h2 : ‖x‖ ≤ ‖(y : E)‖ + |t| := by
            calc ‖(y : E) + t • e‖ ≤ ‖(y : E)‖ + ‖t • e‖ := norm_add_le _ _
              _ = ‖(y : E)‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg b))
        linarith
  have hint_y : Integrable (fun y : (ℝ ∙ e)ᗮ ↦
      Real.exp (‖b‖ * |t| - c) *
        Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2 + ‖b‖ * ‖(y : E)‖)) volume := by
    refine ((integrable_rexp_neg_mul_norm_sq_local (E := (ℝ ∙ e)ᗮ)
      (by positivity : 0 < κ / 4)).const_mul
      (Real.exp (‖b‖ * |t| - c + ‖b‖ ^ 2 / κ))).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    have hny : ‖y‖ = ‖(y : E)‖ := rfl
    have hcomp := linear_le_quarter_sq_add_div hκ (a := ‖b‖) (t := ‖(y : E)‖)
    rw [← hny] at hcomp ⊢
    exact Real.exp_le_exp.mpr (by linarith)
  refine (lintegral_mono hF_le).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Joint log-concavity of the orthogonal slice kernel on `ℝ × (ℝ ∙ e)ᗮ`. -/
private lemma logConcave_slice_ereal {κ : ℝ} {V : E → EReal} {e : E} {P : Set E}
    (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V) (hbot : ∀ x, V x ≠ ⊥)
    (hPc : Convex ℝ P) :
    TauCeti.LogConcave (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
      P.indicator (fun x : E ↦
        EReal.exp (-(V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)))) ((p.2 : E) + p.1 • e) *
        ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(p.2 : E)‖ ^ 2))) := by
  set H : E → EReal := fun x ↦ V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hH_conv : Convex ℝ {p : E × ℝ | H p.1 ≤ p.2} :=
    VariationalAnalysis.isStronglyConvexWith_iff.mp hV
  have hH_bot : ∀ x : E, H x ≠ ⊥ := fun x ↦ by
    rcases eq_or_ne (V x) ⊤ with htop | htop
    · dsimp only [H]; rw [htop, EReal.top_sub_coe]; simp
    · dsimp only [H]
      rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  let mapLin : ℝ × (ℝ ∙ e)ᗮ →ₗ[ℝ] E :=
    { toFun := fun p ↦ (p.2 : E) + p.1 • e
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, smul_smul] }
  have hlc_ind : TauCeti.LogConcave ((mapLin ⁻¹' P).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    (TauCeti.logConcave_indicator_iff one_ne_zero).mpr (hPc.linear_preimage mapLin)
  have hlc_left : TauCeti.LogConcave
      (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ P.indicator (fun x : E ↦ EReal.exp (-H x)) (mapLin p)) := by
    have heq_left : (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
        P.indicator (fun x : E ↦ EReal.exp (-H x)) (mapLin p)) =
        ((mapLin ⁻¹' P).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
          (fun p ↦ EReal.exp (-H (mapLin p))) := by
      ext p; by_cases hp : mapLin p ∈ P <;> simp [hp]
    rw [heq_left]
    exact hlc_ind.mul ((logConcave_ereal_exp_neg hH_conv hH_bot).comp_affineMap mapLin.toAffineMap)
  let lin2 : ℝ × (ℝ ∙ e)ᗮ →ₗ[ℝ] E := (ℝ ∙ e)ᗮ.subtype.comp (LinearMap.snd ℝ ℝ (ℝ ∙ e)ᗮ)
  have hlc_right : TauCeti.LogConcave (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
      ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(p.2 : E)‖ ^ 2))) := by
    have heq : (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
          ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(p.2 : E)‖ ^ 2))) =
        (fun x : E ↦ ENNReal.ofReal (Real.exp (-(κ / 2) * ‖x‖ ^ 2))) ∘ lin2 := by
      ext p; dsimp only [lin2]; rfl
    rw [heq]
    have hbase := TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := E) (half_pos hκ).le
    have hbase' : TauCeti.LogConcave
        (fun x : E ↦ ENNReal.ofReal (Real.exp (-(κ / 2) * ‖x‖ ^ 2))) := by
      simpa only [neg_mul] using hbase
    exact hbase'.comp_affineMap lin2.toAffineMap
  exact hlc_left.mul hlc_right

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise evaluation of the orthogonal slice kernel on `((y : E) + t • e)`. -/
private lemma slice_ereal_eval {κ : ℝ} {V : E → EReal} {e : E} {P : Set E}
    (he : ‖e‖ = 1) (hbot : ∀ x, V x ≠ ⊥) (t : ℝ) (y : (ℝ ∙ e)ᗮ) :
    P.indicator (fun x : E ↦
        EReal.exp (-(V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)))) ((y : E) + t • e) *
        ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) =
      P.indicator (fun x ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * erealNegExp V x))
        ((y : E) + t • e) := by
  set x := (y : E) + t • e
  by_cases hxP : x ∈ P
  · simp only [Set.indicator_of_mem hxP]
    have hnorm : ‖x‖ ^ 2 = ‖(y : E)‖ ^ 2 + t ^ 2 := TauCeti.norm_add_smul_sq e he y t
    rcases eq_or_ne (V x) ⊤ with htop | htop
    · rw [htop, EReal.top_sub_coe, EReal.neg_top, EReal.exp_bot, zero_mul,
        erealNegExp_eq_zero_of_eq_top htop, mul_zero, ENNReal.ofReal_zero]
    · rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_sub, ← EReal.coe_neg, EReal.exp_coe,
        erealNegExp_eq_exp_neg_toReal htop (hbot x), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; rw [hnorm]; ring
  · simp [hxP]

/-- Marginal law of `x ↦ ⟪x, e⟫` under the conditioned measure `(ρ P)⁻¹ • ρ.restrict P`. -/
private lemma map_inner_condMeasure_ereal_eq {κ : ℝ} {V : E → EReal} {e : E} {P : Set E}
    (he : ‖e‖ = 1) (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥)
    (hZ : 0 < logConcaveERealPartition V) (hPm : MeasurableSet P)
    (hPpos : 0 < logConcaveERealMeasure V P)
    (hG_lt_top : ∀ t : ℝ,
      ∫⁻ y : (ℝ ∙ e)ᗮ,
        P.indicator (fun x : E ↦
          EReal.exp (-(V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)))) ((y : E) + t • e) *
          ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) ∂volume < (∞ : ℝ≥0∞))
    (hP_ne_top : logConcaveERealMeasure V P ≠ (∞ : ℝ≥0∞)) :
    ((logConcaveERealMeasure V P)⁻¹ • (logConcaveERealMeasure V).restrict P).map
        (fun x : E ↦ ⟪x, e⟫) =
      volume.withDensity fun t ↦ ENNReal.ofReal
        (((logConcaveERealMeasure V P).toReal * logConcaveERealPartition V)⁻¹ *
          Real.exp (-(κ / 2) * t ^ 2) *
          (∫⁻ y : (ℝ ∙ e)ᗮ,
            P.indicator (fun x : E ↦
              EReal.exp (-(V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)))) ((y : E) + t • e) *
              ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) ∂volume).toReal) := by
  set ρ := logConcaveERealMeasure V
  set G : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y : (ℝ ∙ e)ᗮ,
    P.indicator (fun x : E ↦
      EReal.exp (-(V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)))) ((y : E) + t • e) *
      ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) ∂volume
  set c_norm : ℝ := ((ρ P).toReal * logConcaveERealPartition V)⁻¹
  set p : ℝ → ℝ := fun t ↦ c_norm * Real.exp (-(κ / 2) * t ^ 2) * (G t).toReal
  have hP_toReal_pos : 0 < (ρ P).toReal := ENNReal.toReal_pos hPpos.ne' hP_ne_top
  have hinner_meas : Measurable (fun x : E ↦ ⟪x, e⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hy_orth_fn : ∀ y : (ℝ ∙ e)ᗮ, ⟪(y : E), e⟫ = 0 := fun y ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (ℝ ∙ e) (y : E)).mp y.property e
      (Submodule.subset_span (Set.mem_singleton e))
  have hy_inner_fn : ∀ (t : ℝ) (y : (ℝ ∙ e)ᗮ), ⟪(y : E) + t • e, e⟫ = t := fun t y ↦ by
    rw [inner_add_left, hy_orth_fn y, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, he]
    simp
  have hdens_meas : Measurable (fun x : E ↦ ENNReal.ofReal (logConcaveERealDensity V x)) := by
    rw [logConcaveERealDensity_def V]
    exact (measurable_const.mul (measurable_erealNegExp_of_lsc hlsc)).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hinner_meas hs, withDensity_apply _ hs]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (hinner_meas hs)]
  rw [show ρ ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P) =
      ∫⁻ x : E, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
        (fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x)) x ∂volume by
    rw [show ρ = logConcaveERealMeasure V from rfl, logConcaveERealMeasure_def,
      withDensity_apply _ ((hinner_meas hs).inter hPm),
      ← lintegral_indicator ((hinner_meas hs).inter hPm)]]
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hprod_eq : ∫⁻ x : E, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
        (fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x)) x ∂volume =
      ∫⁻ t : ℝ, ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
        (fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x)) ((y : E) + t • e)
        ∂volume ∂volume := by
    have h1 := hmp.lintegral_comp_emb
      (TauCeti.orthogonalLineEquiv e he).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
        (fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x)) x)
    rw [← h1, lintegral_prod_symm]
    · simp_rw [TauCeti.orthogonalLineEquiv_apply]
    · exact ((hdens_meas.indicator ((hinner_meas hs).inter hPm)).comp
        (TauCeti.orthogonalLineEquiv e he).continuous.measurable).aemeasurable
  rw [hprod_eq, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hPpos.ne'),
      ← lintegral_indicator hs]
  refine lintegral_congr fun t ↦ ?_
  by_cases hts : t ∈ s
  · rw [Set.indicator_of_mem hts]
    have hslice : ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
          (fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x)) ((y : E) + t • e) ∂volume =
        ENNReal.ofReal ((logConcaveERealPartition V)⁻¹ * Real.exp (-(κ / 2) * t ^ 2)) * G t := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      refine lintegral_congr fun y ↦ ?_
      by_cases hmem : (y : E) + t • e ∈ P
      · have hmem_inter : (y : E) + t • e ∈ (fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P :=
          ⟨by simpa only [mem_preimage, hy_inner_fn t y] using hts, hmem⟩
        rw [Set.indicator_of_mem hmem_inter, slice_ereal_eval he hbot t y,
          Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [logConcaveERealDensity_apply]
        have hcancel : Real.exp (-(κ / 2) * t ^ 2) * Real.exp ((κ / 2) * t ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        calc (logConcaveERealPartition V)⁻¹ * erealNegExp V ((y : E) + t • e)
            = (logConcaveERealPartition V)⁻¹ *
                (Real.exp (-(κ / 2) * t ^ 2) * Real.exp ((κ / 2) * t ^ 2)) *
                erealNegExp V ((y : E) + t • e) := by rw [hcancel, mul_one]
          _ = (logConcaveERealPartition V)⁻¹ * Real.exp (-(κ / 2) * t ^ 2) *
                (Real.exp ((κ / 2) * t ^ 2) * erealNegExp V ((y : E) + t • e)) := by ring
      · have hnot_inter : (y : E) + t • e ∉ (fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P := fun h ↦ hmem h.2
        rw [Set.indicator_of_notMem hnot_inter, slice_ereal_eval he hbot t y,
          Set.indicator_of_notMem hmem, mul_zero]
    rw [hslice]
    have hinvP : (ρ P)⁻¹ = ENNReal.ofReal (ρ P).toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hP_toReal_pos, ENNReal.ofReal_toReal hP_ne_top]
    have hnn1 : 0 ≤ (ρ P).toReal⁻¹ := inv_nonneg.mpr hP_toReal_pos.le
    have hnn2 : 0 ≤ (logConcaveERealPartition V)⁻¹ * Real.exp (-(κ / 2) * t ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le
    have hGt : G t = ENNReal.ofReal (G t).toReal := (ENNReal.ofReal_toReal (hG_lt_top t).ne).symm
    rw [hinvP, ← mul_assoc, ← ENNReal.ofReal_mul hnn1]
    conv_lhs => rw [hGt]
    rw [← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2)]
    congr 1; simp only [c_norm, mul_inv]; ring
  · rw [Set.indicator_of_notMem hts]
    have hzero : ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
          (fun x ↦ ENNReal.ofReal (logConcaveERealDensity V x)) ((y : E) + t • e) ∂volume = 0 := by
      refine (lintegral_eq_zero_iff' ?_).mpr (.of_forall fun y ↦ ?_)
      · exact ((hdens_meas.indicator ((hinner_meas hs).inter hPm)).comp
          ((continuous_subtypeVal.add continuous_const).measurable)).aemeasurable
      · simp [Set.indicator, hy_inner_fn t y, hts]
    rw [hzero, mul_zero]

/-- **Extended-real conditional Brascamp--Lieb variance bound**: let `V : E → EReal` be
`κ`-strongly convex (`0 < κ`), lower semicontinuous, and never `⊥`, with
`0 < logConcaveERealPartition V`, and let `P : Set E` be a measurable convex set with
`0 < logConcaveERealMeasure V P`. Writing `ρ = logConcaveERealMeasure V` and
`b = (ρ P).toReal⁻¹ • ∫ x in P, x ∂ρ`, every direction `v : E` satisfies
`(ρ P).toReal⁻¹ * ∫ x in P, ⟪x - b, v⟫ ^ 2 ∂ρ ≤ ‖v‖ ^ 2 / κ`. -/
theorem condVariance_inner_le_of_isStronglyConvexWith {κ : ℝ} {V : E → EReal}
    (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V) (hlsc : LowerSemicontinuous V)
    (hbot : ∀ x, V x ≠ ⊥) (hZ : 0 < logConcaveERealPartition V) {P : Set E}
    (hPm : MeasurableSet P) (hPc : Convex ℝ P)
    (hPpos : 0 < logConcaveERealMeasure V P) (v : E) :
    (logConcaveERealMeasure V P).toReal⁻¹ *
        ∫ x in P,
          ⟪x - (logConcaveERealMeasure V P).toReal⁻¹ •
            ∫ y in P, y ∂(logConcaveERealMeasure V), v⟫ ^ 2
          ∂(logConcaveERealMeasure V) ≤
      ‖v‖ ^ 2 / κ := by
  by_cases hv : v = 0
  · subst hv; simp
  have hdom := exists_ne_top_of_partition_pos hZ
  set ρ := logConcaveERealMeasure V
  have hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_logConcaveERealMeasure hκ hV hlsc hbot hZ
  have hP_ne_top : ρ P ≠ (∞ : ℝ≥0∞) := measure_ne_top ρ P
  have hP_toReal_pos : 0 < (ρ P).toReal := ENNReal.toReal_pos hPpos.ne' hP_ne_top
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  set ρP : Measure E := (ρ P)⁻¹ • ρ.restrict P
  have hρP_prob : IsProbabilityMeasure ρP := by
    refine ⟨?_⟩
    simp only [ρP, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hPpos.ne' hP_ne_top
  set H : E → EReal := fun x ↦ V x - (((κ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hH_lsc : LowerSemicontinuous H :=
    lowerSemicontinuous_sub_continuous_coe hlsc (continuous_const.mul (continuous_norm.pow 2))
  set F : ℝ × (ℝ ∙ e)ᗮ → ℝ≥0∞ := fun p ↦
    P.indicator (fun x : E ↦ EReal.exp (-H x)) ((p.2 : E) + p.1 • e) *
      ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(p.2 : E)‖ ^ 2))
  have hF_meas : Measurable F := by
    have hmap : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ (p.2 : E) + p.1 • e) :=
      ((continuous_subtypeVal.comp continuous_snd).add
        (continuous_fst.smul continuous_const)).measurable
    have hexp_H : Measurable (fun x : E ↦ EReal.exp (-H x)) :=
      (EReal.exp_monotone.measurable).comp (continuous_neg.measurable.comp hH_lsc.measurable)
    have hgauss_y : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
        ENNReal.ofReal (Real.exp (-(κ / 2) * ‖(p.2 : E)‖ ^ 2))) :=
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_subtypeVal.comp continuous_snd).norm.pow 2))).measurable.ennreal_ofReal
    exact ((hexp_H.indicator hPm).comp hmap).mul hgauss_y
  set G : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y : (ℝ ∙ e)ᗮ, F (t, y) ∂volume
  have hG_lc : TauCeti.LogConcave G :=
    (logConcave_slice_ereal hκ hV hbot hPc).lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume (ℝ ∙ e)ᗮ h0 h1) hF_meas
  have hG_meas : Measurable G := hF_meas.lintegral_prod_right'
  have hG_lt_top : ∀ t : ℝ, G t < (∞ : ℝ≥0∞) := fun t ↦
    lintegral_slice_ereal_lt_top hκ he hV hlsc hbot hdom t
  set c_norm : ℝ := ((ρ P).toReal * logConcaveERealPartition V)⁻¹
  have hc_norm_pos : 0 < c_norm := inv_pos.mpr (mul_pos hP_toReal_pos hZ)
  set p : ℝ → ℝ := fun t ↦ c_norm * Real.exp (-(κ / 2) * t ^ 2) * (G t).toReal
  have hp_meas : Measurable p :=
    (measurable_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))).measurable).mul hG_meas.ennreal_toReal
  have hp_nn : ∀ t, 0 ≤ p t := fun t ↦ by positivity
  have hinner_meas : Measurable (fun x : E ↦ ⟪x, e⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hmap_eq :
      ρP.map (fun x : E ↦ ⟪x, e⟫) = volume.withDensity (fun t ↦ ENNReal.ofReal (p t)) :=
    map_inner_condMeasure_ereal_eq he hlsc hbot hZ hPm hPpos hG_lt_top hP_ne_top
  have hp_int : ∫ t : ℝ, p t = 1 := by
    have hprob_map : IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (p t))) := by
      rw [← hmap_eq]
      exact (Measure.isProbabilityMeasure_map_iff hinner_meas.aemeasurable).mpr hρP_prob
    have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (p t) = 1 := by
      have h1 := hprob_map.measure_univ
      simpa [withDensity_apply _ MeasurableSet.univ] using h1
    have hp_integrable : Integrable p volume := by
      refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun t ↦ ‖p t‖ₑ) = fun t ↦ ENNReal.ofReal (p t) := by
        ext t; exact Real.eNorm_eq_ofReal (hp_nn t)
      rw [heq, hlint]; exact ENNReal.one_lt_top
    have h1 := ofReal_integral_eq_lintegral_ofReal hp_integrable (.of_forall hp_nn)
    rw [hlint] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  have hp_lc : TauCeti.LogConcave
      (fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * p t)) := by
    have heq : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * p t)) =
        (fun _ ↦ ENNReal.ofReal c_norm) * G := by
      ext t
      have hcancel : Real.exp ((κ / 2) * t ^ 2) * p t = c_norm * (G t).toReal := by
        simp only [p]
        have hexp : Real.exp ((κ / 2) * t ^ 2) * Real.exp (-(κ / 2) * t ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp ((κ / 2) * t ^ 2) * (c_norm * Real.exp (-(κ / 2) * t ^ 2) * (G t).toReal)
            = c_norm * (Real.exp ((κ / 2) * t ^ 2) * Real.exp (-(κ / 2) * t ^ 2)) *
                (G t).toReal := by ring
          _ = c_norm * (G t).toReal := by rw [hexp, mul_one]
      simp only [Pi.mul_apply, hcancel, ENNReal.ofReal_mul hc_norm_pos.le,
        ENNReal.ofReal_toReal (hG_lt_top t).ne]
    rw [heq]
    exact (TauCeti.logConcave_const (ENNReal.ofReal c_norm)).mul hG_lc
  have h1d : variance (id : ℝ → ℝ) (ρP.map (fun x : E ↦ ⟪x, e⟫)) ≤ κ⁻¹ := by
    rw [hmap_eq]
    exact variance_le_inv_of_logConcave_mul_exp hκ hp_meas hp_nn hp_int hp_lc
  rw [variance_id_map hinner_meas.aemeasurable,
    variance_eq_integral hinner_meas.aemeasurable] at h1d
  set b : E := (ρ P).toReal⁻¹ • ∫ y in P, y ∂ρ
  have hmean_e : ∫ x : E, ⟪x, e⟫ ∂ρP = ⟪b, e⟫ := by
    have hint_id : Integrable (id : E → E) (ρ.restrict P) :=
      ((memLp_id_two_logConcaveERealMeasure hκ hV hlsc hbot hZ).integrable one_le_two).restrict
    simp only [ρP, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have hcomm : ∫ x in P, ⟪x, e⟫ ∂ρ = ⟪∫ y in P, y ∂ρ, e⟫ := by
      have h := (innerSL ℝ e).integral_comp_comm hint_id
      simp only [innerSL_apply_apply, id_eq] at h
      simpa only [real_inner_comm] using h
    rw [hcomm]
    simp only [b, inner_smul_left, RCLike.conj_to_real]
  have hvar_e : (ρ P).toReal⁻¹ * ∫ x in P, ⟪x - b, e⟫ ^ 2 ∂ρ ≤ κ⁻¹ := by
    rw [hmean_e] at h1d
    simp only [ρP, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h1d
    simpa only [inner_sub_left] using h1d
  have hv_eq : v = ‖v‖ • e := by
    simp only [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hscale : ∀ x : E, ⟪x - b, v⟫ ^ 2 = ‖v‖ ^ 2 * ⟪x - b, e⟫ ^ 2 := fun x ↦ by
    conv_lhs => rw [hv_eq]
    rw [inner_smul_right, mul_pow]
  simp_rw [hscale, integral_const_mul]
  calc (ρ P).toReal⁻¹ * (‖v‖ ^ 2 * ∫ x in P, ⟪x - b, e⟫ ^ 2 ∂ρ)
      = ‖v‖ ^ 2 * ((ρ P).toReal⁻¹ * ∫ x in P, ⟪x - b, e⟫ ^ 2 ∂ρ) := by ring
    _ ≤ ‖v‖ ^ 2 * κ⁻¹ := mul_le_mul_of_nonneg_left hvar_e (sq_nonneg _)
    _ = ‖v‖ ^ 2 / κ := by rw [div_eq_mul_inv]

/-- **Unconditional extended-real Brascamp--Lieb directional variance bound**: for a proper,
lower semicontinuous, `κ`-strongly convex potential `V : E → EReal` (`0 < κ`) with
`0 < logConcaveERealPartition V`,
`variance (fun x ↦ ⟪x, v⟫) (logConcaveERealMeasure V) ≤ ‖v‖ ^ 2 / κ` for every `v : E`. -/
theorem variance_inner_logConcaveERealMeasure_le {κ : ℝ} {V : E → EReal}
    (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥)
    (hZ : 0 < logConcaveERealPartition V) (v : E) :
    variance (fun x : E ↦ ⟪x, v⟫) (logConcaveERealMeasure V) ≤ ‖v‖ ^ 2 / κ := by
  have : IsProbabilityMeasure (logConcaveERealMeasure V) :=
    isProbabilityMeasure_logConcaveERealMeasure hκ hV hlsc hbot hZ
  have h := condVariance_inner_le_of_isStronglyConvexWith hκ hV hlsc hbot hZ
    MeasurableSet.univ convex_univ (by simp) v
  simp only [measure_univ, ENNReal.toReal_one, inv_one, one_mul, one_smul,
    Measure.restrict_univ] at h
  have hint_id : Integrable (id : E → E) (logConcaveERealMeasure V) :=
    (memLp_id_two_logConcaveERealMeasure hκ hV hlsc hbot hZ).integrable one_le_two
  have hmeas : Measurable (fun x : E ↦ ⟪x, v⟫) :=
    (continuous_id'.inner continuous_const).measurable
  rw [variance_eq_integral hmeas.aemeasurable]
  have hmean : ∫ x : E, ⟪x, v⟫ ∂(logConcaveERealMeasure V) =
      ⟪∫ y : E, y ∂(logConcaveERealMeasure V), v⟫ := by
    have hcomm := (innerSL ℝ v).integral_comp_comm hint_id
    simp only [innerSL_apply_apply, id_eq] at hcomm
    simpa only [real_inner_comm] using hcomm
  rw [hmean]
  simpa only [inner_sub_left] using h

end Multivariate

section LoewnerCovariance

/-- **Extended-real Brascamp--Lieb covariance matrix bound (Loewner order)**: for a proper,
lower semicontinuous, `κ`-strongly convex potential `V : EuclideanSpace ℝ ι → EReal` (`0 < κ`) with
`0 < logConcaveERealPartition V`, the covariance matrix satisfies
`TauCeti.covMatrix (logConcaveERealMeasure V) ≤ (κ⁻¹ : ℝ) • (1 : Matrix ι ι ℝ)`. -/
theorem covMatrix_logConcaveERealMeasure_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {κ : ℝ} {V : EuclideanSpace ℝ ι → EReal}
    (hκ : 0 < κ) (hV : VariationalAnalysis.IsStronglyConvexWith κ V)
    (hlsc : LowerSemicontinuous V) (hbot : ∀ x, V x ≠ ⊥)
    (hZ : 0 < logConcaveERealPartition V) :
    TauCeti.covMatrix (logConcaveERealMeasure V) ≤ (κ⁻¹ : ℝ) • (1 : Matrix ι ι ℝ) := by
  set ρ := logConcaveERealMeasure V
  have hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_logConcaveERealMeasure hκ hV hlsc hbot hZ
  have hmem : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 ρ :=
    memLp_id_two_logConcaveERealMeasure hκ hV hlsc hbot hZ
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a ↦ ?_
  · exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (κ⁻¹ : ℝ))).sub
      (TauCeti.isHermitian_covMatrix ρ)
  · set v : EuclideanSpace ℝ ι := WithLp.toLp 2 a
    have hvar : variance (fun x ↦ ⟪x, v⟫) ρ ≤ ‖v‖ ^ 2 / κ :=
      variance_inner_logConcaveERealMeasure_le hκ hV hlsc hbot hZ v
    have hcov_bilin : a ⬝ᵥ (TauCeti.covMatrix ρ *ᵥ a) = variance (fun x ↦ ⟪x, v⟫) ρ := by
      have hb := TauCeti.covarianceBilin_eq_covMatrix ρ hmem v v
      rw [ProbabilityTheory.covarianceBilin_self hmem v] at hb
      have hcomm : (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫) = fun x ↦ ⟪x, v⟫ := by
        ext x; exact (real_inner_comm v x).symm
      rw [hcomm] at hb
      have hinner : ⟪v, (TauCeti.covMatrix ρ).toEuclideanLin v⟫ =
          a ⬝ᵥ (TauCeti.covMatrix ρ *ᵥ a) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, v]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm]
      linarith
    have hid_quad : a ⬝ᵥ (((κ⁻¹ : ℝ) • (1 : Matrix ι ι ℝ)) *ᵥ a) = ‖v‖ ^ 2 / κ := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        div_eq_mul_inv, mul_comm (‖v‖ ^ 2)]
      congr 1
      rw [← real_inner_self_eq_norm_sq v]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      rfl
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, hid_quad, hcov_bilin]
    linarith

end LoewnerCovariance

end MeasureTheory
